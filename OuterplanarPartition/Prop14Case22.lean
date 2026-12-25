import OuterplanarPartition.Prop13Case14
import OuterplanarPartition.Prop14Case21

/-!
# Property 14: Case 2.2.3 (Fig. 32) and Case 2.2.4 (Double Fan Peel)

This module formalizes the final two cases of Gonçalves's Property 14:
1. `cappedFan_with_splitLastFace_props`: Reusable fan builder where the last face `(v, e_{t-1}, e_t)`
   has support edge `v - e_t` in `A` (`v - f_{t-1}, e_t - f_{t-1} ∈ A`; `e_{t-1} - f_{t-1}, e_{t-1} - e_t ∈ B`).
   Works for all `2 ≤ e_nodes.length`, covering both Case 2.2.3's `e`-fan (Fig. 32) and Case 2.2.4's `f`-fan.
2. `IsCOG.glue_twoComp_bridgePaths`: Glues a connected COG `G1` to a 2-component COG `G2`
   (`HasTwoCompsSep G2 S2 u v`) along two disjoint bridge paths `Pu` (from `u`) and `Pv` (from `v`),
   preserving `IsCOG`, `ConnectedOn`, and EVERY `IsSide` and `IsCOGBridge` of `G1`.
3. `prop14_case_223`: Subcase `z = x` and `y + 2 ≤ w < a_path.length` (Fig. 32).
4. `prop14_case_224`: Subcase `0 < x`, `z = x - 1`, and `y < w < a_path.length` (double fan peel).
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_rotateOuter22 (W : WTriangulation V) (k : ℕ) :
    ∃ W' : WTriangulation V,
      W'.verts = W.verts ∧ W'.G = W.G ∧ W'.innerFaces = W.innerFaces ∧
      W'.numEdges = W.numEdges ∧ W'.outerCycle.length = W.outerCycle.length ∧
      ∀ (m : ℕ) (hm : m < W'.outerCycle.length),
        W'.outerCycle[m]'hm =
          W.outerCycle[(k + m) % W.outerCycle.length]'(Nat.mod_lt _ (by have := W.houter_len; omega)) :=
  ⟨W.rotateOuter k, W.rotateOuter_verts k, W.rotateOuter_G k, W.rotateOuter_innerFaces k,
    W.rotateOuter_numEdges k, W.rotateOuter_outerCycle_length k,
    fun m hm => W.rotateOuter_outerCycle_getElem k m hm⟩


/-! ### General `twoSum_side` Side & Bridge Preservation (No Bridge Requirement on Glued Edge) -/

private lemma common_neighbor_twoSum_side_left_of_ne {α : Type*} {G1 G2 : SimpleGraph α}
    {S1 S2 : Set α} {u v : α}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) {x y : α} (hxy : G1.Adj x y) (hne : s(x, y) ≠ s(u, v)) (w : α) :
    ((G1 ⊔ G2).Adj x w ∧ (G1 ⊔ G2).Adj y w) ↔ (G1.Adj x w ∧ G1.Adj y w) := by
  have hmem_uv : ∀ z : α, z ∈ S1 → z ∈ S2 → z = u ∨ z = v := fun z hz1 hz2 => by have h : z ∈ ({u, v} : Set α) := hinter ▸ ⟨hz1, hz2⟩; exact h
  have hadj_of_uv : ∀ a b : α, a ∈ S1 → b ∈ S1 → G2.Adj a b → G1.Adj a b := fun a b ha1 hb1 hab2 => by
    have hne_ab : a ≠ b := G2.ne_of_adj hab2
    rcases hmem_uv a ha1 (h2 hab2).1 with rfl | rfl <;> rcases hmem_uv b hb1 (h2 hab2).2 with rfl | rfl
    · exact (hne_ab rfl).elim
    · exact huv1
    · exact huv1.symm
    · exact (hne_ab rfl).elim
  constructor
  · rintro ⟨hxw, hyw⟩
    have hx1 := (h1 hxy).1; have hy1 := (h1 hxy).2
    rcases hxw with hx1w | hx2w <;> rcases hyw with hy1w | hy2w
    · exact ⟨hx1w, hy1w⟩
    · exact ⟨hx1w, hadj_of_uv y w hy1 (h1 hx1w).2 hy2w⟩
    · exact ⟨hadj_of_uv x w hx1 (h1 hy1w).2 hx2w, hy1w⟩
    · exfalso
      have hne_xy := G1.ne_of_adj hxy
      rcases hmem_uv x hx1 (h2 hx2w).1 with rfl | rfl <;> rcases hmem_uv y hy1 (h2 hy2w).1 with rfl | rfl
      · exact hne_xy rfl
      · exact hne rfl
      · exact hne Sym2.eq_swap
      · exact hne_xy rfl
  · rintro ⟨h1', h2'⟩; exact ⟨Or.inl h1', Or.inl h2'⟩

private lemma IsSide.twoSum_side_left_of_ne {α : Type*} {G1 G2 : SimpleGraph α}
    {S1 S2 : Set α} {u v : α}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) {x y : α} (hside : IsSide G1 x y) (hne : s(x, y) ≠ s(u, v)) :
    IsSide (G1 ⊔ G2) x y :=
  ⟨Or.inl hside.1, fun w1 w2 a1 b1 a2 b2 =>
    let ⟨p1, q1⟩ := (common_neighbor_twoSum_side_left_of_ne h1 h2 hinter huv1 hside.1 hne w1).mp ⟨a1, b1⟩
    let ⟨p2, q2⟩ := (common_neighbor_twoSum_side_left_of_ne h1 h2 hinter huv1 hside.1 hne w2).mp ⟨a2, b2⟩
    hside.2 w1 w2 p1 q1 p2 q2⟩

private lemma IsSide.twoSum_side_right_of_ne {α : Type*} {G1 G2 : SimpleGraph α}
    {S1 S2 : Set α} {u v : α}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv2 : G2.Adj u v) {x y : α} (hside : IsSide G2 x y) (hne : s(x, y) ≠ s(u, v)) :
    IsSide (G1 ⊔ G2) x y := by
  rw [sup_comm]; exact hside.twoSum_side_left_of_ne h2 h1 (by rw [Set.inter_comm, hinter]) huv2 hne

private lemma IsCOGBridge.twoSum_side_left_of_ne {α : Type*} {G1 G2 : SimpleGraph α}
    {S1 S2 : Set α} {u v : α}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) {x y : α} (hbr : IsCOGBridge G1 x y) (hne : s(x, y) ≠ s(u, v)) :
    IsCOGBridge (G1 ⊔ G2) x y :=
  ⟨Or.inl hbr.1, fun w ⟨a1, b1⟩ =>
    hbr.2 w ((common_neighbor_twoSum_side_left_of_ne h1 h2 hinter huv1 hbr.1 hne w).mp ⟨a1, b1⟩)⟩

/-! ### Reusable Helpers for Cases 2.2.3 & 2.2.4 -/

/-- Gluing a connected COG `G1` (on `S1`) to a 2-component COG `G2` (on `S2`, separating `u` and `v`)
along two nodup paths `Pu` (starting at `u`) and `Pv` (starting at `v`) whose edges lie in `G1` and
are bridges in `G2`. Preserves `IsCOG`, `ConnectedOn`, and ALL `IsSide`s and `IsCOGBridge`s of `G1`. -/
lemma IsCOG.glue_twoComp_bridgePaths {α : Type*} [Fintype α] [DecidableEq α]
    {G1 G2 : SimpleGraph α} {S1 S2 : Set α} {u v : α}
    (hG1 : IsCOG G1) (hG2 : IsCOG G2)
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (hconn1 : ConnectedOn G1 S1) (h2c : HasTwoCompsSep G2 S2 u v)
    (Pu Pv : List α) (hPu_pos : 1 ≤ Pu.length) (hPv_pos : 1 ≤ Pv.length)
    (hPu_nodup : Pu.Nodup) (hPv_nodup : Pv.Nodup)
    (hPu_head : Pu[0]'(by omega) = u) (hPv_head : Pv[0]'(by omega) = v)
    (hinter : S1 ∩ S2 = (Pu.toFinset : Set α) ∪ (Pv.toFinset : Set α))
    (hPu_G1 : ∀ (k : ℕ) (hk : k + 1 < Pu.length), G1.Adj (Pu[k]'(by omega)) (Pu[k + 1]'hk))
    (hPu_br : ∀ (k : ℕ) (hk : k + 1 < Pu.length), IsCOGBridge G2 (Pu[k]'(by omega)) (Pu[k + 1]'hk))
    (hPv_G1 : ∀ (k : ℕ) (hk : k + 1 < Pv.length), G1.Adj (Pv[k]'(by omega)) (Pv[k + 1]'hk))
    (hPv_br : ∀ (k : ℕ) (hk : k + 1 < Pv.length), IsCOGBridge G2 (Pv[k]'(by omega)) (Pv[k + 1]'hk)) :
    IsCOG (G1 ⊔ G2) ∧
    ConnectedOn (G1 ⊔ G2) (S1 ∪ S2) ∧
    (∀ a b : α, IsSide G1 a b → IsSide (G1 ⊔ G2) a b) ∧
    (∀ a b : α, IsCOGBridge G1 a b → IsCOGBridge (G1 ⊔ G2) a b) := by
  let Cu : Set α := {z ∈ S2 | G2.Reachable u z}
  let Cv : Set α := {z ∈ S2 | G2.Reachable v z}
  let Gu := restrictSet G2 Cu
  let Gv := restrictSet G2 Cv
  have hu_Cu : u ∈ Cu := ⟨h2c.1, Reachable.rfl⟩
  have hv_Cv : v ∈ Cv := ⟨h2c.2.1, Reachable.rfl⟩
  have hCu_disj_Cv : Disjoint Cu Cv := by
    rw [Set.disjoint_left]; intro z hzu hzv; exact h2c.2.2.1 (hzu.2.trans hzv.2.symm)
  have hCu_union_Cv : Cu ∪ Cv = S2 := by
    ext z; constructor
    · rintro (h | h) <;> exact h.1
    · intro hz; rcases h2c.2.2.2 z hz with h | h
      · exact Or.inl ⟨hz, h.symm⟩
      · exact Or.inr ⟨hz, h.symm⟩
  have hG2_eq : G2 = Gu ⊔ Gv := by
    ext x y; constructor
    · intro hxy
      have hx2 := (h2 hxy).1; have hy2 := (h2 hxy).2
      rcases h2c.2.2.2 x hx2 with hxu | hxv
      · exact Or.inl ⟨hxy, ⟨hx2, hxu.symm⟩, ⟨hy2, hxu.symm.trans hxy.reachable⟩⟩
      · exact Or.inr ⟨hxy, ⟨hx2, hxv.symm⟩, ⟨hy2, hxv.symm.trans hxy.reachable⟩⟩
    · rintro (h | h) <;> exact h.1
  have hPu_sub_Cu : (Pu.toFinset : Set α) ⊆ Cu := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hz))
    have hz_S2 : Pu[k]'hk ∈ S2 := (show Pu[k]'hk ∈ S1 ∩ S2 by rw [hinter]; exact Or.inl hz).2
    have hreach : G2.Reachable u (Pu[k]'hk) := by
      rw [← hPu_head]
      exact path_reachable (fun j hj => (hPu_br j hj).1) (by omega) hk
    exact ⟨hz_S2, hreach⟩
  have hPv_sub_Cv : (Pv.toFinset : Set α) ⊆ Cv := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hz))
    have hz_S2 : Pv[k]'hk ∈ S2 := (show Pv[k]'hk ∈ S1 ∩ S2 by rw [hinter]; exact Or.inr hz).2
    have hreach : G2.Reachable v (Pv[k]'hk) := by
      rw [← hPv_head]
      exact path_reachable (fun j hj => (hPv_br j hj).1) (by omega) hk
    exact ⟨hz_S2, hreach⟩
  have hS1_inter_Cu : S1 ∩ Cu = (Pu.toFinset : Set α) := by
    ext z; constructor
    · rintro ⟨hz1, hzu⟩
      have hmem : z ∈ (Pu.toFinset : Set α) ∪ (Pv.toFinset : Set α) := hinter ▸ ⟨hz1, hzu.1⟩
      rcases hmem with hu' | hv'
      · exact hu'
      · exact (Set.disjoint_left.mp hCu_disj_Cv hzu (hPv_sub_Cv hv')).elim
    · intro hz; exact ⟨(show z ∈ S1 ∩ S2 by rw [hinter]; exact Or.inl hz).1, hPu_sub_Cu hz⟩
  have h1u_inter_Cv : (S1 ∪ Cu) ∩ Cv = (Pv.toFinset : Set α) := by
    ext z; constructor
    · rintro ⟨hz1 | hzu, hzv⟩
      · have hmem : z ∈ (Pu.toFinset : Set α) ∪ (Pv.toFinset : Set α) := hinter ▸ ⟨hz1, hzv.1⟩
        rcases hmem with hu' | hv'
        · exact (Set.disjoint_left.mp hCu_disj_Cv (hPu_sub_Cu hu') hzv).elim
        · exact hv'
      · exact (Set.disjoint_left.mp hCu_disj_Cv hzu hzv).elim
    · intro hz; exact ⟨Or.inl (show z ∈ S1 ∩ S2 by rw [hinter]; exact Or.inr hz).1, hPv_sub_Cv hz⟩
  have hGu_cog : IsCOG Gu := hG2.restrictSet_isCOG Cu
  have hGv_cog : IsCOG Gv := hG2.restrictSet_isCOG Cv
  have hGu_supp : SupportedOn Gu Cu := restrictSet_supportedOn G2 Cu
  have hGv_supp : SupportedOn Gv Cv := restrictSet_supportedOn G2 Cv
  have hGu_conn : ConnectedOn Gu Cu := by
    have hr : ∀ z ∈ Cu, Gu.Reachable u z := fun z hz => by
      obtain ⟨p⟩ := hz.2
      have hsub : ∀ {a b : α} (q : G2.Walk a b), a ∈ Cu → Gu.Reachable a b := fun q => by
        induction q with
        | nil => intro _; exact Reachable.rfl
        | cons h12 _ ih =>
          intro ha1
          have ha2 : _ ∈ Cu := ⟨(h2 h12).2, ha1.2.trans h12.reachable⟩
          exact (show Gu.Adj _ _ from ⟨h12, ha1, ha2⟩).reachable.trans (ih ha2)
      exact hsub p hu_Cu
    exact ⟨⟨u, hu_Cu⟩, fun a ha b hb => (hr a ha).symm.trans (hr b hb)⟩
  have hGv_conn : ConnectedOn Gv Cv := by
    have hr : ∀ z ∈ Cv, Gv.Reachable v z := fun z hz => by
      obtain ⟨p⟩ := hz.2
      have hsub : ∀ {a b : α} (q : G2.Walk a b), a ∈ Cv → Gv.Reachable a b := fun q => by
        induction q with
        | nil => intro _; exact Reachable.rfl
        | cons h12 _ ih =>
          intro ha1
          have ha2 : _ ∈ Cv := ⟨(h2 h12).2, ha1.2.trans h12.reachable⟩
          exact (show Gv.Adj _ _ from ⟨h12, ha1, ha2⟩).reachable.trans (ih ha2)
      exact hsub p hv_Cv
    exact ⟨⟨v, hv_Cv⟩, fun a ha b hb => (hr a ha).symm.trans (hr b hb)⟩
  have h1u := hG1.glue_along_bridge_path hGu_cog h1 hGu_supp Pu hPu_pos hPu_nodup hS1_inter_Cu hPu_G1
    (fun k hk => ⟨⟨(hPu_br k hk).1,
      hPu_sub_Cu (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem (by omega)))),
      hPu_sub_Cu (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hk)))⟩,
      fun w ⟨a1, b1⟩ => (hPu_br k hk).2 w ⟨a1.1, b1.1⟩⟩)
  have h1u_supp : SupportedOn (G1 ⊔ Gu) (S1 ∪ Cu) := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (h1 h).1, Or.inl (h1 h).2⟩
    · exact ⟨Or.inr (hGu_supp h).1, Or.inr (hGu_supp h).2⟩
  have h1u_conn : ConnectedOn (G1 ⊔ Gu) (S1 ∪ Cu) :=
    ConnectedOn.of_sup_overlap hconn1 hGu_conn
      (show u ∈ S1 ∩ Cu by rw [hS1_inter_Cu, ← hPu_head]; exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem _))).1 hu_Cu
  have hall := h1u.1.glue_along_bridge_path hGv_cog h1u_supp hGv_supp Pv hPv_pos hPv_nodup h1u_inter_Cv
    (fun k hk => Or.inl (hPv_G1 k hk))
    (fun k hk => ⟨⟨(hPv_br k hk).1,
      hPv_sub_Cv (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem (by omega)))),
      hPv_sub_Cv (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hk)))⟩,
      fun w ⟨a1, b1⟩ => (hPv_br k hk).2 w ⟨a1.1, b1.1⟩⟩)
  have hall_eq : G1 ⊔ G2 = (G1 ⊔ Gu) ⊔ Gv := by rw [hG2_eq, sup_assoc]
  have hS_eq : S1 ∪ S2 = (S1 ∪ Cu) ∪ Cv := by rw [← hCu_union_Cv, Set.union_assoc]
  have hall_conn : ConnectedOn (G1 ⊔ G2) (S1 ∪ S2) := by
    rw [hall_eq, hS_eq]
    exact ConnectedOn.of_sup_overlap h1u_conn hGv_conn
      (show v ∈ (S1 ∪ Cu) ∩ Cv by rw [h1u_inter_Cv, ← hPv_head]; exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem _))).1 hv_Cv
  refine ⟨hall_eq.symm ▸ hall.1, hall_conn,
    fun a b hs => hall_eq.symm ▸ hall.2.1 _ _ (h1u.2.1 _ _ hs),
    fun a b hb => hall_eq.symm ▸ hall.2.2.1 _ _ (h1u.2.2.1 _ _ hb)⟩

/-- Reusable fan builder where faces `0..t-2` have rim caps in `A` (`v-f_k ∈ B`) and the last face
`(v, e_{t-1}, e_t)` has support edge `v-e_t` in `A` (`v-f_{t-1}, e_t-f_{t-1} ∈ A`; `e_{t-1}-f_{t-1}, e_{t-1}-e_t ∈ B`).
Works for all `2 ≤ e_nodes.length`, covering both Case 2.2.3's `e`-fan (Fig. 32) and Case 2.2.4's `f`-fan. -/
lemma cappedFan_with_splitLastFace_props (v : V) (e_nodes : List V) (ef : List (Tri V))
    (he_len : 2 ≤ e_nodes.length) (hef_len : ef.length + 1 = e_nodes.length)
    (he_nodup : e_nodes.Nodup) (hef_nodup : ef.Nodup) (hv_not_e : v ∉ e_nodes)
    (hef_tri : ∀ (k : ℕ) (hk : k < ef.length) (hk1 : k + 1 < e_nodes.length),
      (ef[k]'hk).1 = {e_nodes[k]'(by omega), e_nodes[k + 1]'hk1, v}) :
    let t := ef.length
    let FA := cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega) ⊔
      (singleEdgeGraph (origVert v) (origVert (e_nodes[t]'(by omega))) ⊔
       triangleCap (origVert v) (origVert (e_nodes[t]'(by omega))) (fVert (ef[t - 1]'(by omega))))
    let FB := pendantStar (origVert v) ef (t - 1) (by omega) ⊔
      singleEdgeGraph (origVert (e_nodes[t - 1]'(by omega))) (fVert (ef[t - 1]'(by omega))) ⊔
      singleEdgeGraph (origVert (e_nodes[t - 1]'(by omega))) (origVert (e_nodes[t]'(by omega)))
    let Gfan := cappedRimFanBase v e_nodes (t - 1) (by omega) ⊔
      singleEdgeGraph v (e_nodes[t]'(by omega)) ⊔
      singleEdgeGraph (e_nodes[t - 1]'(by omega)) (e_nodes[t]'(by omega))
    ExtendableStellation Gfan (insert v e_nodes.toFinset) ef.toFinset FA FB ∧
    IsCOG FA ∧
    ConnectedOn FA (stellVerts (insert v e_nodes.toFinset) ef.toFinset : Set (StellVert V)) ∧
    IsSide FA (origVert v) (origVert (e_nodes[0]'(by omega))) ∧
    IsSide FA (origVert v) (origVert (e_nodes[t]'(by omega))) ∧
    (∀ (k : ℕ) (hk : k + 1 < t), FA.Adj (origVert (e_nodes[k]'(by omega))) (origVert (e_nodes[k + 1]'(by omega)))) ∧
    (∀ (x y : V), Gfan.Adj x y ↔
      (∃ (k : ℕ) (hk : k < e_nodes.length), s(x, y) = s(v, e_nodes[k]'hk)) ∨
      (∃ (k : ℕ) (hk : k + 1 < e_nodes.length), s(x, y) = s(e_nodes[k]'(by omega), e_nodes[k + 1]'hk))) := by
  intro t FA FB Gfan
  have ht1 : 1 ≤ t := by omega
  let et1 := e_nodes[t - 1]'(by omega)
  let et := e_nodes[t]'(by omega)
  let ft1 := ef[t - 1]'(by omega)
  have hv_ne_et : v ≠ et := fun h => hv_not_e (h ▸ List.getElem_mem (by omega))
  have hv_ne_et1 : v ≠ et1 := fun h => hv_not_e (h ▸ List.getElem_mem (by omega))
  have het_ne_et1 : et ≠ et1 := fun h => by
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
      (h : e_nodes.get ⟨t, by omega⟩ = e_nodes.get ⟨t - 1, by omega⟩))
    dsimp at hfin; omega
  have hv_ne_et' : origVert v ≠ origVert et := fun h => hv_ne_et (Sum.inl.inj h)
  have hbase_ext := cappedRimFan_extendableStellation v e_nodes ef he_nodup hef_nodup hv_not_e hef_tri
    (t - 1) (by omega) (by omega)
  have hbase_props := cappedRimFan_props v e_nodes ef he_nodup hef_nodup hv_not_e (t - 1) (by omega) (by omega)
  obtain ⟨hcog0, hsupp0, hconn0, _, hside_first0, _, hspokes0, hrims0, _, _⟩ := hbase_props
  let F0 := cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega)
  let Tcap := singleEdgeGraph (origVert v) (origVert et) ⊔
    triangleCap (origVert v) (origVert et) (fVert ft1)
  let S0 : Set (StellVert V) := cappedRimFanVerts v e_nodes ef (t - 1)
  let Scap : Set (StellVert V) := {origVert v, origVert et, fVert ft1}
  have hv_S0 : origVert v ∈ S0 := Or.inl (Or.inl rfl)
  have het_not_S0 : origVert et ∉ S0 := by
    intro hmem; simp only [S0, cappedRimFanVerts] at hmem
    rcases hmem with (h | ⟨k, hk, hkle, h⟩) | ⟨k, hk, _, h⟩
    · exact hv_ne_et (Sum.inl.inj h).symm
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
        (Sum.inl.inj h : e_nodes.get ⟨t, by omega⟩ = e_nodes.get ⟨k, hk⟩))
      dsimp at hfin; omega
    · exact Sum.inl_ne_inr h
  have hft1_not_S0 : fVert ft1 ∉ S0 := by
    intro hmem; simp only [S0, cappedRimFanVerts] at hmem
    rcases hmem with (h | ⟨_, _, _, h⟩) | ⟨k, hk, hklt, h⟩
    · exact Sum.inr_ne_inl h
    · exact Sum.inr_ne_inl h
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hef_nodup)
        (Sum.inr.inj h : ef.get ⟨t - 1, by omega⟩ = ef.get ⟨k, hk⟩))
      dsimp at hfin; omega
  have hS0_inter_Scap : S0 ∩ Scap = {origVert v} := by
    ext z; simp only [Scap, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl⟩; rfl; exact (het_not_S0 hz).elim; exact (hft1_not_S0 hz).elim
    · rintro rfl; exact ⟨hv_S0, Or.inl rfl⟩
  have hS0_eq_stell : S0 = (stellVerts (cappedRimFanBaseVerts v e_nodes (t - 1)) (cappedRimFanFaces ef (t - 1)) : Set (StellVert V)) :=
    cappedRimFanVerts_eq_stellVerts v e_nodes ef (t - 1) (by omega) (by omega)
  have hS_union : S0 ∪ Scap = (stellVerts (insert v e_nodes.toFinset) ef.toFinset : Set (StellVert V)) := by
    ext x; cases x with
    | inl u =>
      simp only [S0, Scap, cappedRimFanVerts, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
        Finset.mem_coe, origVert_mem_stellVerts, Finset.mem_insert, List.mem_toFinset, List.mem_iff_getElem]
      constructor
      · rintro ((rfl | ⟨k, hk, _, rfl⟩) | (rfl | rfl))
        · exact Or.inl rfl
        · exact Or.inr ⟨k, hk, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t, by omega, rfl⟩
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · by_cases h : k = t
          · subst h; exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr ⟨k, hk, by omega, rfl⟩)
    | inr f =>
      simp only [S0, Scap, cappedRimFanVerts, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or,
        Finset.mem_coe, fVert_mem_stellVerts, List.mem_toFinset, List.mem_iff_getElem]
      constructor
      · rintro (⟨k, hk, _, rfl⟩ | rfl)
        · exact ⟨k, hk, rfl⟩
        · exact ⟨t - 1, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases h : k = t - 1
        · subst h; exact Or.inr rfl
        · exact Or.inl ⟨k, hk, by omega, rfl⟩
  have h0_br := singleEdge_isCOGBridge hv_ne_et'
  have h0_supp : SupportedOn (singleEdgeGraph (origVert v) (origVert et)) {origVert v, origVert et} :=
    singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl)
  have hTcap_cog := (singleEdge_isCOG hv_ne_et').attachTriangle_cap h0_supp h0_br.isSide (w := fVert ft1) (by simp)
  have hTcap_supp : SupportedOn Tcap Scap := fun x y h => by
    rcases h with h | h
    · exact singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr (Or.inl rfl)) h
    · exact triangleCap_supportedOn (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h
  have hTcap_conn : ConnectedOn Tcap Scap := by
    refine ⟨⟨origVert v, Or.inl rfl⟩, fun a ha b hb => ?_⟩
    have hr : ∀ z ∈ Scap, Tcap.Reachable (origVert v) z := by
      rintro z (rfl | rfl | rfl)
      · exact Reachable.rfl
      · exact SimpleGraph.Adj.reachable (show Tcap.Adj _ _ from Or.inl (singleEdgeGraph_self_adj hv_ne_et'))
      · exact SimpleGraph.Adj.reachable (show Tcap.Adj _ _ from Or.inr (Or.inl (singleEdgeGraph_self_adj Sum.inl_ne_inr)))
    exact (hr a ha).symm.trans (hr b hb)
  -- `ExtendableStellation` via `of_union` of `hbase_ext` and `extendableStellation_singleTri` (`vwInA=false, wuInA=true`)
  have hft1_eq : ft1.1 = {v, et, et1} := by
    have h0 := hef_tri (t - 1) (by omega) (by omega)
    have hidx : e_nodes[t - 1 + 1]'(by omega) = et := by congr 1; omega
    rw [hidx] at h0; rw [h0]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp [et1], by rintro (rfl | rfl | rfl) <;> simp [et1]⟩
  have htri_last := extendableStellation_singleTri hv_ne_et het_ne_et1 hv_ne_et1.symm hft1_eq false true
  dsimp only at htri_last
  simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq] at htri_last
  have hG_eq : cappedRimFanBase v e_nodes (t - 1) (by omega) ⊔
      (singleEdgeGraph v et ⊔ singleEdgeGraph et et1 ⊔ singleEdgeGraph et1 v) = Gfan := by
    have hle : singleEdgeGraph et1 v ≤ cappedRimFanBase v e_nodes (t - 1) (by omega) := fun a b hab => by
      have hsp := hbase_ext.le_stellation_left (hspokes0 (t - 1) (by omega) le_rfl)
      change (cappedRimFanBase v e_nodes (t - 1) (by omega)).Adj v et1 at hsp
      rcases hab.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsp.symm
      · exact hsp
    rw [singleEdgeGraph_comm et et1]
    calc cappedRimFanBase v e_nodes (t - 1) (by omega) ⊔
          (singleEdgeGraph v et ⊔ singleEdgeGraph et1 et ⊔ singleEdgeGraph et1 v)
        = (cappedRimFanBase v e_nodes (t - 1) (by omega) ⊔ singleEdgeGraph et1 v) ⊔
          singleEdgeGraph v et ⊔ singleEdgeGraph et1 et := by ac_rfl
      _ = Gfan := by rw [sup_eq_left.mpr hle]
  have hV_eq : cappedRimFanBaseVerts v e_nodes (t - 1) ∪ {v, et, et1} = insert v e_nodes.toFinset := by
    ext u; simp only [cappedRimFanBaseVerts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
    constructor
    · rintro ((rfl | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, by omega, rfl⟩
      · exact Or.inr ⟨t - 1, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases h : k = t
        · subst h; exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)
  have hF_disj : Disjoint (cappedRimFanFaces ef (t - 1)) {ft1} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    simp only [cappedRimFanFaces, List.mem_toFinset, List.mem_iff_getElem, List.length_take,
      List.getElem_take] at hmem
    rcases hmem with ⟨k, hk, hEq⟩
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hef_nodup)
      (hEq : ef.get ⟨k, by omega⟩ = ef.get ⟨t - 1, by omega⟩))
    dsimp at hfin; omega
  have hF_eq : cappedRimFanFaces ef (t - 1) ∪ {ft1} = ef.toFinset := by
    ext tr; simp only [cappedRimFanFaces, Finset.mem_union, Finset.mem_singleton,
      List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨t - 1, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases h : k = t - 1
      · subst h; exact Or.inr rfl
      · exact Or.inl ⟨k, by omega, rfl⟩
  have hcomb := hbase_ext.of_union htri_last hG_eq hV_eq hF_disj hF_eq (by
    intro a b h1 h2
    have hnoB0 : ¬ (pendantStar (origVert v) ef (t - 1) (by omega)).Adj (origVert a) (origVert b) := by
      have hno : ∀ (n : ℕ) (hn : n ≤ ef.length), ¬ (pendantStar (origVert v) ef n hn).Adj (origVert a) (origVert b) := by
        intro n; induction n with
        | zero => intro _ h; exact h
        | succ q ihq =>
          intro hq h; rcases h with h1' | h2'
          · exact ihq (by omega) h1'
          · rcases h2'.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Sum.inl_ne_inr h
      exact hno (t - 1) (by omega)
    have hA0 : F0.Adj (origVert a) (origVert b) := (hbase_ext.adj_orig_iff_not_right h1).mpr hnoB0
    have ha_in0 : origVert a ∈ S0 := (hsupp0 hA0).1
    have hb_in0 : origVert b ∈ S0 := (hsupp0 hA0).2
    have ha_ne_et : a ≠ et := fun h => het_not_S0 (h ▸ ha_in0)
    have hb_ne_et : b ≠ et := fun h => het_not_S0 (h ▸ hb_in0)
    have hnoB_last : ¬ (singleEdgeGraph (origVert et1) (fVert ft1) ⊔ singleEdgeGraph (origVert et) (origVert et1)).Adj
        (origVert a) (origVert b) := by
      rintro (h' | h')
      · rcases h'.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Sum.inl_ne_inr h
      · rcases h'.2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha_ne_et (Sum.inl.inj h)
        · exact hb_ne_et (Sum.inl.inj h)
    have hA_last := (htri_last.adj_orig_iff_not_right h2).mpr hnoB_last
    exact ⟨fun _ => hA_last, fun _ => hA0⟩)
  have hA_eq : F0 ⊔ (Tcap ⊔ singleEdgeGraph (origVert et1) (origVert v)) = FA := by
    have hle : singleEdgeGraph (origVert et1) (origVert v) ≤ F0 := fun x y hxy => by
      have hsp := hspokes0 (t - 1) (by omega) le_rfl
      rcases hxy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsp.symm
      · exact hsp
    calc F0 ⊔ (Tcap ⊔ singleEdgeGraph (origVert et1) (origVert v))
        = (F0 ⊔ singleEdgeGraph (origVert et1) (origVert v)) ⊔ Tcap := by ac_rfl
      _ = FA := by rw [sup_eq_left.mpr hle]
  have hB_eq : pendantStar (origVert v) ef (t - 1) (by omega) ⊔
      (singleEdgeGraph (origVert et1) (fVert ft1) ⊔ singleEdgeGraph (origVert et) (origVert et1)) = FB := by
    simp only [FB, singleEdgeGraph_comm (origVert et) (origVert et1)]; ac_rfl
  have hext_fan : ExtendableStellation Gfan (insert v e_nodes.toFinset) ef.toFinset FA FB := by
    change ExtendableStellation _ _ _
      (F0 ⊔ (Tcap ⊔ singleEdgeGraph (origVert et1) (origVert v)))
      (pendantStar (origVert v) ef (t - 1) (by omega) ⊔
        (singleEdgeGraph (origVert et1) (fVert ft1) ⊔ singleEdgeGraph (origVert et) (origVert et1))) at hcomb
    rwa [hA_eq, hB_eq] at hcomb
  have hGfan_adj : ∀ (x y : V), Gfan.Adj x y ↔
      (∃ (k : ℕ) (hk : k < e_nodes.length), s(x, y) = s(v, e_nodes[k]'hk)) ∨
      (∃ (k : ℕ) (hk : k + 1 < e_nodes.length), s(x, y) = s(e_nodes[k]'(by omega), e_nodes[k + 1]'hk)) := by
    have hbase : ∀ (m : ℕ) (hm : m < e_nodes.length) (x y : V),
        (cappedRimFanBase v e_nodes m hm).Adj x y ↔
        (∃ (k : ℕ) (hk : k < e_nodes.length), k ≤ m ∧ s(x, y) = s(v, e_nodes[k]'hk)) ∨
        (∃ (k : ℕ) (hk : k + 1 < e_nodes.length), k < m ∧ s(x, y) = s(e_nodes[k]'(by omega), e_nodes[k + 1]'hk)) := by
      intro m; induction m with
      | zero =>
        intro hm x y
        have hne0 : v ≠ e_nodes[0]'hm := fun h => hv_not_e (h ▸ List.getElem_mem hm)
        simp only [cappedRimFanBase, singleEdgeGraph_adj_iff hne0, Nat.le_zero, Nat.not_lt_zero,
          false_and, exists_false, or_false]
        exact ⟨fun h => ⟨0, hm, rfl, Sym2.eq_iff.mpr h⟩, fun ⟨k, _, hk0, he⟩ => by subst hk0; exact Sym2.eq_iff.mp he⟩
      | succ r ihr =>
        intro hm x y
        have hne1 : v ≠ e_nodes[r + 1]'hm := fun h => hv_not_e (h ▸ List.getElem_mem hm)
        have hne2 : e_nodes[r]'(by omega) ≠ e_nodes[r + 1]'hm := fun h => by
          have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
            (h : e_nodes.get ⟨r, by omega⟩ = e_nodes.get ⟨r + 1, hm⟩))
          dsimp at hfin; omega
        simp only [cappedRimFanBase, SimpleGraph.sup_adj, ihr (by omega),
          singleEdgeGraph_adj_iff hne1, singleEdgeGraph_adj_iff hne2]
        constructor
        · rintro (((⟨k, hk, hkr, he⟩ | ⟨k, hk, hkr, he⟩) | h1) | h2)
          · exact Or.inl ⟨k, hk, by omega, he⟩
          · exact Or.inr ⟨k, hk, by omega, he⟩
          · exact Or.inl ⟨r + 1, hm, le_rfl, Sym2.eq_iff.mpr h1⟩
          · exact Or.inr ⟨r, hm, by omega, Sym2.eq_iff.mpr h2⟩
        · rintro (⟨k, hk, hkr, he⟩ | ⟨k, hk, hkr, he⟩)
          · by_cases h : k = r + 1
            · subst h; exact Or.inl (Or.inr (Sym2.eq_iff.mp he))
            · exact Or.inl (Or.inl (Or.inl ⟨k, hk, by omega, he⟩))
          · by_cases h : k = r
            · subst h; exact Or.inr (Sym2.eq_iff.mp he)
            · exact Or.inl (Or.inl (Or.inr ⟨k, hk, by omega, he⟩))
    intro x y
    have hv_ne_et0 : v ≠ e_nodes[t]'(by omega) := hv_ne_et
    have het_ne_et10 : e_nodes[t - 1]'(by omega) ≠ e_nodes[t]'(by omega) := het_ne_et1.symm
    simp only [Gfan, SimpleGraph.sup_adj, hbase (t - 1) (by omega),
      singleEdgeGraph_adj_iff hv_ne_et0, singleEdgeGraph_adj_iff het_ne_et10]
    constructor
    · rintro (((⟨k, hk, _, he⟩ | ⟨k, hk, _, he⟩) | h1) | h2)
      · exact Or.inl ⟨k, hk, he⟩
      · exact Or.inr ⟨k, hk, he⟩
      · exact Or.inl ⟨t, by omega, Sym2.eq_iff.mpr h1⟩
      · exact Or.inr ⟨t - 1, by omega, by
          have he := Sym2.eq_iff.mpr h2; simp_rw [show t - 1 + 1 = t by omega]; exact he⟩
    · rintro (⟨k, hk, he⟩ | ⟨k, hk, he⟩)
      · by_cases h : k = t
        · subst h; exact Or.inl (Or.inr (Sym2.eq_iff.mp he))
        · exact Or.inl (Or.inl (Or.inl ⟨k, hk, by omega, he⟩))
      · by_cases h : k = t - 1
        · subst h; simp_rw [show t - 1 + 1 = t by omega] at he
          exact Or.inr (Sym2.eq_iff.mp he)
        · exact Or.inl (Or.inl (Or.inr ⟨k, hk, by omega, he⟩))
  have hFA_side_first : IsSide FA (origVert v) (origVert (e_nodes[0]'(by omega))) :=
    hside_first0.oneSum_left hsupp0 hTcap_supp hS0_inter_Scap
  have hFA_side_last : IsSide FA (origVert v) (origVert et) :=
    (hTcap_cog.2.2.2.2.2 h0_br).oneSum_right hsupp0 hTcap_supp hS0_inter_Scap
  refine ⟨hext_fan,
    hcog0.oneSum hTcap_cog.1 hsupp0 hTcap_supp hS0_inter_Scap.subset,
    hS_union ▸ ConnectedOn.of_sup_overlap hconn0 hTcap_conn hv_S0 (Or.inl rfl),
    hFA_side_first,
    hFA_side_last,
    fun k hk => Or.inl (hrims0 k (by omega) (by omega)),
    hGfan_adj⟩

/-- The last rim `(e_{t-1}, e_t)` in `cappedFan_with_lastSpokeCap_props` is an outer side of `FA`
(its only common neighbor in `FA` is `origVert v`). -/
lemma cappedFan_with_lastSpokeCap_side_lastRim (v : V) (e_nodes : List V) (ef : List (Tri V))
    (he_len : 3 ≤ e_nodes.length) (hef_len : ef.length + 1 = e_nodes.length)
    (he_nodup : e_nodes.Nodup) (hef_nodup : ef.Nodup) (hv_not_e : v ∉ e_nodes) :
    let t := ef.length
    let FA := cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega) ⊔
      triangleCap (origVert v) (origVert (e_nodes[t - 1]'(by omega))) (origVert (e_nodes[t]'(by omega))) ⊔
      triangleCap (origVert v) (origVert (e_nodes[t]'(by omega))) (fVert (ef[t - 1]'(by omega)))
    IsSide FA (origVert (e_nodes[t - 1]'(by omega))) (origVert (e_nodes[t]'(by omega))) := by
  intro t FA
  let et1 := e_nodes[t - 1]'(by omega)
  let et := e_nodes[t]'(by omega)
  let ft1 := ef[t - 1]'(by omega)
  have het_ne_et1 : et1 ≠ et := fun h => by
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
      (h : e_nodes.get ⟨t - 1, by omega⟩ = e_nodes.get ⟨t, by omega⟩))
    dsimp at hfin; omega
  have hv_ne_et1 : v ≠ et1 := fun h => hv_not_e (h ▸ List.getElem_mem (by omega))
  have hsupp0 := (cappedRimFan_props v e_nodes ef he_nodup hef_nodup hv_not_e (t - 1) (by omega) (by omega)).2.1
  have het_not_S0 : origVert et ∉ cappedRimFanVerts v e_nodes ef (t - 1) := by
    intro hmem; simp only [cappedRimFanVerts] at hmem
    rcases hmem with (h | ⟨k, hk, hkle, h⟩) | ⟨_, _, _, h⟩
    · exact hv_not_e (Sum.inl.inj h ▸ List.getElem_mem (by omega))
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
        (Sum.inl.inj h : e_nodes.get ⟨t, by omega⟩ = e_nodes.get ⟨k, hk⟩))
      dsimp at hfin; omega
    · exact Sum.inl_ne_inr h
  have hft1_not_S0 : fVert ft1 ∉ cappedRimFanVerts v e_nodes ef (t - 1) := by
    intro hmem; simp only [cappedRimFanVerts] at hmem
    rcases hmem with (h | ⟨_, _, _, h⟩) | ⟨k, hk, hklt, h⟩
    · exact Sum.inr_ne_inl h
    · exact Sum.inr_ne_inl h
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hef_nodup)
        (Sum.inr.inj h : ef.get ⟨t - 1, by omega⟩ = ef.get ⟨k, hk⟩))
      dsimp at hfin; omega
  have honly_v : ∀ w : StellVert V, FA.Adj (origVert et1) w → FA.Adj (origVert et) w → w = origVert v := by
    intro w h1 h2
    rcases h2 with (h20 | h2a) | h2b
    · exact (het_not_S0 (hsupp0 h20).1).elim
    · rcases h2a with h2a1 | h2a2
      · rcases h2a1.2 with ⟨h, _⟩ | ⟨_, rfl⟩
        · exact (hv_not_e (Sum.inl.inj h ▸ List.getElem_mem (by omega))).elim
        · rfl
      · rcases h2a2.2 with ⟨h, _⟩ | ⟨_, rfl⟩
        · exact (het_ne_et1 (Sum.inl.inj h).symm).elim
        · exact (FA.loopless.irrefl _ h1).elim
    · rcases h2b with h2b1 | h2b2
      · rcases h2b1.2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hv_not_e (Sum.inl.inj h ▸ List.getElem_mem (by omega))).elim
        · exact (Sum.inl_ne_inr h).elim
      · rcases h2b2.2 with ⟨_, rfl⟩ | ⟨h, _⟩
        · exfalso
          rcases h1 with (h10 | h1a) | h1b
          · exact hft1_not_S0 (hsupp0 h10).2
          · rcases h1a with h1a1 | h1a2
            · rcases h1a1.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Sum.inr_ne_inl h
            · rcases h1a2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Sum.inr_ne_inl h
          · rcases h1b with h1b1 | h1b2
            · rcases h1b1.2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact hv_ne_et1 (Sum.inl.inj h).symm
              · exact Sum.inl_ne_inr h
            · rcases h1b2.2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact het_ne_et1 (Sum.inl.inj h)
              · exact Sum.inl_ne_inr h
        · exact (Sum.inl_ne_inr h).elim
  refine ⟨Or.inl (Or.inr (Or.inr (singleEdgeGraph_self_adj (fun h => het_ne_et1 (Sum.inl.inj h))))),
    fun w1 w2 a1 b1 a2 b2 => (honly_v w1 a1 b1).trans (honly_v w2 a2 b2).symm⟩

/-! ### Case 2.2.3 (`z = x` and `y + 2 ≤ w < a_path.length`, Fig. 32) -/

private lemma case223_tb1 (T_cur W_top T1_raw T1 : WTriangulation V)
    {a_path b_path c_path d_path : List V} {x y w : ℕ}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)
    (hyw : y + 2 ≤ w) (hw : w < a_path.length)
    (e_nodes : List V) (he_len3 : 3 ≤ e_nodes.length)
    (he_start : e_nodes[0]'(by omega) = a_path[w]'hw)
    (he_end : e_nodes[e_nodes.length - 1]'(by omega) = a_path[y]'pre.hy)
    (he_chordless : ∀ (a b : ℕ) (hb : b < e_nodes.length) (_hab : a + 2 ≤ b),
      ¬ W_top.G.Adj (e_nodes[a]'(by omega)) (e_nodes[b]'hb))
    (hWtop_outer : W_top.outerCycle =
      T_cur.outerArc (pre.idxD x le_rfl pre.hx) (pre.idxA w (by omega) hw))
    (hWtop_le : W_top.G ≤ T_cur.G)
    (hT1_raw_outer : T1_raw.outerCycle =
      W_top.outerArc (cycNext W_top.houter_len ⟨0, by have := W_top.houter_len; omega⟩)
        (cycPrev W_top.houter_len ⟨0, by have := W_top.houter_len; omega⟩) ++ pathInterior e_nodes)
    (hT1_raw_G : T1_raw.G = deleteVert W_top.G (d_path[x]'pre.hx))
    (hT1_G : T1.G = T1_raw.G)
    (hT1_len : T1.outerCycle.length = T1_raw.outerCycle.length)
    (hT1_get : ∀ (m : ℕ) (hm : m < T1.outerCycle.length),
      T1.outerCycle[m]'hm =
        T1_raw.outerCycle[(T1_raw.outerCycle.length - 1 + m) % T1_raw.outerCycle.length]'(Nat.mod_lt _
          (by have := T1_raw.houter_len; omega))) :
    IsThreeBoundary T1
      [e_nodes[e_nodes.length - 2]'(by omega), e_nodes[e_nodes.length - 1]'(by omega)]
      ((a_path.drop y).take (w - y + 1))
      e_nodes.dropLast := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len
  have hx := pre.hx; have hy := pre.hy; have ho := pre.outer_len
  let iu := pre.idxD x le_rfl hx
  let iv := pre.idxA w (by omega) hw
  change W_top.outerCycle = T_cur.outerArc iu iv at hWtop_outer
  have hd_uv : outerDist iu iv = 1 + (w - y) := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
    have h1 : 1 + (d_path.length - x) + (w - y) + T_cur.outerCycle.length - (d_path.length - x) =
        (1 + (w - y)) + T_cur.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_len : W_top.outerCycle.length = w - y + 2 := by
    rw [hWtop_outer, T_cur.outerArc_length, hd_uv]; omega
  let iv0 : Fin W_top.outerCycle.length := ⟨0, by omega⟩
  have hnext : cycNext W_top.houter_len iv0 = ⟨1, by omega⟩ := by
    apply Fin.ext; simp only [cycNext, iv0, hWtop_len]; rw [Nat.mod_eq_of_lt (by omega)]
  have hprev : cycPrev W_top.houter_len iv0 = ⟨w - y + 1, by omega⟩ := by
    apply Fin.ext; simp only [cycPrev, iv0, hWtop_len, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hd_arc : outerDist (cycNext W_top.houter_len iv0) (cycPrev W_top.houter_len iv0) = w - y := by
    rw [hnext, hprev]; unfold outerDist; dsimp
    have h1 : w - y + 1 + W_top.outerCycle.length - 1 = (w - y) + W_top.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_get_a : ∀ (k : ℕ) (hk : k ≤ w - y),
      W_top.outerCycle[1 + k]'(by omega) = a_path[y + k]'(by omega) := fun k hk => by
    simp_rw [hWtop_outer]; rw [T_cur.outerArc_getElem, List.get_eq_getElem]
    have hmod : (iu.val + (1 + k)) % T_cur.outerCycle.length = (pre.idxA (y + k) (by omega) (by omega)).val := by
      simp only [iu, Prop14Preconds.idxD, Prop14Preconds.idxA]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp_rw [hmod]
    have ha1 := pre.get_idxA (y + k) (by omega) (by omega)
    simp only [List.get_eq_getElem] at ha1; exact ha1
  have hraw_eq : T1_raw.outerCycle = (a_path.drop y).take (w - y + 1) ++ pathInterior e_nodes := by
    change T1_raw.outerCycle = W_top.outerArc (cycNext W_top.houter_len iv0)
      (cycPrev W_top.houter_len iv0) ++ pathInterior e_nodes at hT1_raw_outer
    rw [hT1_raw_outer]; congr 1
    apply List.ext_getElem
    · rw [W_top.outerArc_length, hd_arc, List.length_take, List.length_drop]; omega
    · intro k hk1 hk2
      rw [W_top.outerArc_getElem, List.get_eq_getElem, List.getElem_take, List.getElem_drop]
      have hk_le : k ≤ w - y := by rw [W_top.outerArc_length, hd_arc] at hk1; omega
      have hmod : ((cycNext W_top.houter_len iv0).val + k) % W_top.outerCycle.length = 1 + k := by
        rw [hnext]; dsimp; exact Nat.mod_eq_of_lt (by omega)
      simp_rw [hmod]; exact hWtop_get_a k hk_le
  have hraw_len : T1_raw.outerCycle.length = (w - y + 1) + (e_nodes.length - 2) := by
    rw [hraw_eq, List.length_append, List.length_take, List.length_drop, pathInterior_length (by omega)]; omega
  let a1' := [e_nodes[e_nodes.length - 2]'(by omega), e_nodes[e_nodes.length - 1]'(by omega)]
  let b1' := (a_path.drop y).take (w - y + 1)
  let c1' := e_nodes.dropLast
  have hT1_outer : T1.outerCycle = a1'.dropLast ++ b1'.dropLast ++ c1'.dropLast := by
    apply List.ext_getElem
    · simp only [hT1_len, hraw_len, List.length_append, List.length_dropLast, List.length_take,
        List.length_drop, a1', b1', c1', List.length_cons, List.length_nil]; omega
    · intro m hm1 hm2
      rw [hT1_get m hm1]
      have hm_lt : m < (w - y + 1) + (e_nodes.length - 2) := by omega
      cases m with
      | zero =>
        have hpos : (T1_raw.outerCycle.length - 1 + 0) % T1_raw.outerCycle.length =
            (w - y + 1) + (e_nodes.length - 3) := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hpos, hraw_eq]
        rw [List.getElem_append_right (by simp only [List.length_take, List.length_drop]; omega),
            pathInterior_getElem (by omega)]
        rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast,
              List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega),
            List.getElem_append_left (by simp only [a1', List.length_dropLast, List.length_cons, List.length_nil]; omega),
            List.getElem_dropLast]
        simp only [a1', List.getElem_cons_zero]
        congr 1; simp only [List.length_take, List.length_drop]; omega
      | succ m1 =>
        have hpos : (T1_raw.outerCycle.length - 1 + (m1 + 1)) % T1_raw.outerCycle.length = m1 := by
          have : T1_raw.outerCycle.length - 1 + (m1 + 1) = m1 + T1_raw.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos, hraw_eq]
        by_cases h1 : m1 < w - y
        · rw [List.getElem_append_left (by simp only [List.length_take, List.length_drop]; omega),
              List.getElem_take, List.getElem_drop]
          rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast,
                List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega),
              List.getElem_append_right (by simp only [a1', List.length_dropLast, List.length_cons, List.length_nil]; omega),
              List.getElem_dropLast, List.getElem_take, List.getElem_drop]
          congr 1
        · by_cases h2 : m1 = w - y
          · rw [List.getElem_append_left (by simp only [List.length_take, List.length_drop]; omega),
                List.getElem_take, List.getElem_drop]
            rw [List.getElem_append_right (by simp only [a1', b1', List.length_append, List.length_dropLast,
                  List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega),
                List.getElem_dropLast, List.getElem_dropLast]
            simp_rw [show m1 + 1 - (a1'.dropLast ++ b1'.dropLast).length = 0 by
              simp only [a1', b1', List.length_append, List.length_dropLast, List.length_cons,
                List.length_nil, List.length_take, List.length_drop]; omega]
            rw [he_start]; congr 1; omega
          · rw [List.getElem_append_right (by simp only [List.length_take, List.length_drop]; omega),
                pathInterior_getElem (by omega)]
            rw [List.getElem_append_right (by simp only [a1', b1', List.length_append, List.length_dropLast,
                  List.length_cons, List.length_nil, List.length_take, List.length_drop]; omega),
                List.getElem_dropLast, List.getElem_dropLast]
            congr 1; simp only [a1', b1', List.length_append, List.length_dropLast, List.length_cons,
              List.length_nil, List.length_take, List.length_drop]; omega
  exact
    { ha_len := by simp
      hb_len := by simp; omega
      hc_len := by simp; omega
      hab_end := by
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one,
          List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_take, List.getElem_drop, Nat.add_zero]
        exact he_end
      hbc_end := by
        simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop, List.getElem_dropLast]
        rw [he_start]; congr 1; omega
      hca_end := by
        simp only [List.length_dropLast, List.getElem_dropLast, List.getElem_cons_zero]
        congr 1
      houter := hT1_outer
      ha_chordless := fun i j hj hab _ => by simp at hj; omega
      hb_chordless := fun i j hj hab hadj => by
        have hT : T_cur.G.Adj _ _ := hWtop_le (hT1_raw_G ▸ (hT1_G ▸ hadj)).1
        simp only [List.getElem_take, List.getElem_drop] at hT
        exact pre.ha_chordless (y + i) (y + j) (by simp at hj; omega) (by omega) (by omega) hT
      hc_chordless := fun i j hj hab hadj => by
        have hW : W_top.G.Adj _ _ := (hT1_raw_G ▸ (hT1_G ▸ hadj)).1
        simp only [List.getElem_dropLast] at hW
        exact he_chordless i j (by simp at hj; omega) hab hW }

/-- **Case 2.2.3 of Property 14 (Fig. 32)**: `z = x` and `y + 2 ≤ w < a_path.length`. -/
theorem prop14_case_223 (T_cur : WTriangulation V) {a_path b_path c_path d_path : List V} {x y w : ℕ}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)
    (hyw : y + 2 ≤ w) (hw : w < a_path.length)
    (hadj : T_cur.G.Adj (d_path[x]'pre.hx) (a_path[w]'hw))
    (hmin_w : ∀ (w' : ℕ) (hw' : w' < a_path.length), y < w' → w' < w →
      ¬ T_cur.G.Adj (d_path[x]'pre.hx) (a_path[w']'hw'))
    (ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
      (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < T_cur.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B)
    (ih14 : ∀ (T_sub : WTriangulation V) (a' b' c' d' : List V) (x' y' : ℕ)
      (pre' : Prop14Preconds T_sub a' b' c' d' x' y'), T_sub.numEdges < T_cur.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property14Inv T_sub a' b' c' d' x' y' pre' A B) :
    ∃ A B : SimpleGraph (StellVert V),
      Property14Inv T_cur a_path b_path c_path d_path x y pre A B := by
  classical
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len; have hd := pre.hd_pos
  have hx := pre.hx; have hy1 := pre.hy1; have hy := pre.hy; have ho := pre.outer_len
  let dx := d_path[x]'hx
  let ay := a_path[y]'hy
  let aw := a_path[w]'hw
  let iu := pre.idxD x le_rfl hx
  let iv := pre.idxA w (by omega) hw
  have hiu_get : T_cur.outerCycle.get iu = dx := pre.get_idxD x le_rfl hx
  have hiv_get : T_cur.outerCycle.get iv = aw := pre.get_idxA w (by omega) hw
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at this; omega
  have hnot_adj : cycNext T_cur.houter_len iu ≠ iv ∧ cycNext T_cur.houter_len iv ≠ iu := by
    constructor <;> intro h <;> have hval := congrArg Fin.val h <;>
      simp only [cycNext, iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at hval
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hadj_uv : T_cur.G.Adj (T_cur.outerCycle.get iu) (T_cur.outerCycle.get iv) := by
    rw [hiu_get, hiv_get]; exact hadj
  obtain ⟨W_top, W2, hW1_outer, hW2_outer, hW1_le, hW2_le, hsup, _, hverts_union, hverts_inter,
    hfaces_disj, hfaces_union, hW1_lt, hW2_lt⟩ :=
    T_cur.splitAlongChord iu iv hne hadj_uv hnot_adj.1 hnot_adj.2
  rw [hiu_get, hiv_get] at hverts_inter
  have hverts_inter' : W_top.verts ∩ W2.verts = {dx, aw} := by simpa using hverts_inter
  obtain ⟨T_sub, hT_V, hT_G, hT_F, hT_num, hT_len, hT_get⟩ :=
    exists_rotateOuter22 W2 ((a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1))
  have pre' : Prop14Preconds T_sub a_path b_path c_path d_path x w :=
    case22_preconds_same_x T_cur W_top W2 T_sub pre (by omega) hw hW1_outer hW2_outer
      hW2_le hsup hverts_inter' hfaces_union hT_V hT_G hT_F hT_len hT_get
  obtain ⟨A', B', h'⟩ := ih14 T_sub a_path b_path c_path d_path x w pre' (hT_num.symm ▸ hW2_lt)
  have hd_uv : outerDist iu iv = 1 + (w - y) := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
    have h1 : 1 + (d_path.length - x) + (w - y) + T_cur.outerCycle.length - (d_path.length - x) =
        (1 + (w - y)) + T_cur.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_len : W_top.outerCycle.length = w - y + 2 := by
    rw [hW1_outer, T_cur.outerArc_length, hd_uv]; omega
  let iv_dx : Fin W_top.outerCycle.length := ⟨0, by omega⟩
  have hdx_get : W_top.outerCycle.get iv_dx = dx := by
    simp only [iv_dx, List.get_eq_getElem]; simp_rw [hW1_outer]
    rw [T_cur.outerArc_getElem, List.get_eq_getElem]
    have hmod : (iu.val + 0) % T_cur.outerCycle.length = iu.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt iu.isLt]
    simp_rw [hmod]; exact hiu_get
  have hnext_dx : cycNext W_top.houter_len iv_dx = ⟨1, by omega⟩ := by
    apply Fin.ext; simp only [cycNext, iv_dx, hWtop_len]; exact Nat.mod_eq_of_lt (by omega)
  have hprev_dx : cycPrev W_top.houter_len iv_dx = ⟨w - y + 1, by omega⟩ := by
    apply Fin.ext; simp only [cycPrev, iv_dx, hWtop_len, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  have hWtop_get_a : ∀ (k : ℕ) (hk : k ≤ w - y),
      W_top.outerCycle[1 + k]'(by omega) = a_path[y + k]'(by omega) := fun k hk => by
    simp_rw [hW1_outer]; rw [T_cur.outerArc_getElem, List.get_eq_getElem]
    have hmod : (iu.val + (1 + k)) % T_cur.outerCycle.length = (pre.idxA (y + k) (by omega) (by omega)).val := by
      simp only [iu, Prop14Preconds.idxD, Prop14Preconds.idxA]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp_rw [hmod]
    have ha1 := pre.get_idxA (y + k) (by omega) (by omega)
    simp only [List.get_eq_getElem] at ha1; exact ha1
  have hno_chord_dx : ∀ k : Fin W_top.outerCycle.length,
      W_top.G.Adj (W_top.outerCycle.get iv_dx) (W_top.outerCycle.get k) →
      k = cycPrev W_top.houter_len iv_dx ∨ k = cycNext W_top.houter_len iv_dx := by
    intro k hadj_k
    rw [hdx_get] at hadj_k
    by_cases hk0 : k.val = 0
    · exfalso; have : k = iv_dx := Fin.ext hk0
      rw [this, hdx_get] at hadj_k; exact W_top.G.loopless.irrefl dx hadj_k
    · by_cases hk1 : k.val = 1
      · right; rw [hnext_dx]; exact Fin.ext hk1
      · by_cases hkl : k.val = w - y + 1
        · left; rw [hprev_dx]; exact Fin.ext hkl
        · exfalso
          have hk_lt : k.val < w - y + 1 := by have := k.isLt; omega
          have hgk : W_top.outerCycle.get k = a_path[y + (k.val - 1)]'(by omega) := by
            have := hWtop_get_a (k.val - 1) (by omega)
            simp_rw [show 1 + (k.val - 1) = k.val by omega] at this; exact this
          rw [hgk] at hadj_k
          exact hmin_w (y + (k.val - 1)) (by omega) (by omega) (by omega) (hW1_le hadj_k)
  obtain ⟨e_nodes, he_len, he_nodup, he_start, he_end, _, he_spoke, he_rim, he_chordless,
    he_all_nbrs, fanFaces, hfanFaces_mem, T1_raw, hT1_raw_outer, hT1_raw_verts, hT1_raw_G,
    hT1_raw_disj, hT1_raw_union, hT1_raw_lt⟩ :=
    W_top.peelOuterVertexFan (by omega) iv_dx hno_chord_dx
  rw [hdx_get] at he_spoke he_all_nbrs hfanFaces_mem hT1_raw_verts hT1_raw_G
  have he_start' : e_nodes[0]'(by omega) = aw := by
    rw [he_start, hprev_dx]
    have := hWtop_get_a (w - y) le_rfl
    simp_rw [show 1 + (w - y) = w - y + 1 by omega, show y + (w - y) = w by omega] at this
    exact this
  have he_end' : e_nodes[e_nodes.length - 1]'(by omega) = ay := by
    rw [he_end, hnext_dx]
    have := hWtop_get_a 0 (by omega); simpa [ay] using this
  have he_len3 : 3 ≤ e_nodes.length := by
    by_contra hlt; push Not at hlt
    have he2 : e_nodes.length = 2 := by omega
    have hrim0 := he_rim 0 (by omega)
    have h1 : e_nodes[1]'(by omega) = ay := by
      have := he_end'; simp_rw [show e_nodes.length - 1 = 1 by omega] at this; exact this
    rw [he_start', h1] at hrim0
    exact pre.ha_chordless y w hw le_rfl hyw ((T_cur.G.adj_comm _ _).mp (hW1_le hrim0))
  obtain ⟨T1, hT1_V, hT1_G, hT1_F, hT1_num, hT1_len, hT1_get⟩ :=
    exists_rotateOuter22 T1_raw (T1_raw.outerCycle.length - 1)
  let a1' := [e_nodes[e_nodes.length - 2]'(by omega), e_nodes[e_nodes.length - 1]'(by omega)]
  let b1' := (a_path.drop y).take (w - y + 1)
  let c1' := e_nodes.dropLast
  have tb1 : IsThreeBoundary T1 a1' b1' c1' :=
    case223_tb1 T_cur W_top T1_raw T1 pre hyw hw e_nodes he_len3 he_start' he_end' he_chordless
      hW1_outer hW1_le hT1_raw_outer hT1_raw_G hT1_G hT1_len hT1_get
  obtain ⟨A1, B1, h1⟩ := ih13 T1 a1' b1' c1' tb1 (by rw [hT1_num]; exact lt_trans hT1_raw_lt hW1_lt)
  have hext' : ExtendableStellation W2.G W2.verts W2.innerFaces A' B' := by
    rw [← hT_G, ← hT_V, ← hT_F]; exact h'.hext
  have hext1 : ExtendableStellation T1_raw.G T1_raw.verts T1_raw.innerFaces A1 B1 := by
    rw [← hT1_G, ← hT1_V, ← hT1_F]; exact h1.hext
  let t := e_nodes.length - 1
  have ht2 : 2 ≤ t := by omega
  have hdx_not_e : dx ∉ e_nodes := fun h => W_top.G.loopless.irrefl dx ((he_all_nbrs dx).mpr h)
  let ef : List (Tri V) :=
    (List.range t).pmap (fun k hk =>
      have hk' : k + 1 < e_nodes.length := by rw [List.mem_range] at hk; omega
      mkTri (W_top.G.ne_of_adj (he_rim k hk'))
        (W_top.G.ne_of_adj (he_spoke k (by omega))).symm
        (W_top.G.ne_of_adj (he_spoke (k + 1) hk')).symm)
      (fun _ h => h)
  have hef_len : ef.length = t := by simp [ef]
  have hef_tri : ∀ (k : ℕ) (hk : k < ef.length) (hk1 : k + 1 < e_nodes.length),
      (ef[k]'hk).1 = {e_nodes[k]'(by omega), e_nodes[k + 1]'hk1, dx} := fun k hk hk1 => by
    simp [ef, mkTri]
  have hef_nodup : ef.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨k1, hk1⟩ ⟨k2, hk2⟩ hEq
    have hset : ({e_nodes[k1]'(by omega), e_nodes[k1 + 1]'(by omega), dx} : Finset V) =
        {e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), dx} := by
      rw [← hef_tri k1 hk1 (by omega), ← hef_tri k2 hk2 (by omega)]; exact congrArg Subtype.val hEq
    have hinj := List.nodup_iff_injective_get.mp he_nodup
    have hmem1 : e_nodes[k1]'(by omega) ∈ ({e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), dx} : Finset V) :=
      hset ▸ by simp
    have hmem2 : e_nodes[k1 + 1]'(by omega) ∈ ({e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), dx} : Finset V) :=
      hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hne1 : e_nodes[k1]'(by omega) ≠ dx := fun h => hdx_not_e (h ▸ List.getElem_mem _)
    have hne2 : e_nodes[k1 + 1]'(by omega) ≠ dx := fun h => hdx_not_e (h ▸ List.getElem_mem _)
    apply Fin.ext; dsimp
    rcases hmem1 with h1a | h1b | h1c
    · have := congrArg Fin.val (hinj (h1a : e_nodes.get ⟨k1, by omega⟩ = e_nodes.get ⟨k2, by omega⟩))
      dsimp at this; exact this
    · rcases hmem2 with h2a | h2b | h2c
      · have c1 := congrArg Fin.val (hinj (h1b : e_nodes.get ⟨k1, by omega⟩ = e_nodes.get ⟨k2 + 1, by omega⟩))
        have c2 := congrArg Fin.val (hinj (h2a : e_nodes.get ⟨k1 + 1, by omega⟩ = e_nodes.get ⟨k2, by omega⟩))
        dsimp at c1 c2; omega
      · have c1 := congrArg Fin.val (hinj (h1b : e_nodes.get ⟨k1, by omega⟩ = e_nodes.get ⟨k2 + 1, by omega⟩))
        have c2 := congrArg Fin.val (hinj (h2b : e_nodes.get ⟨k1 + 1, by omega⟩ = e_nodes.get ⟨k2 + 1, by omega⟩))
        dsimp at c1 c2; omega
      · exact (hne2 h2c).elim
    · exact (hne1 h1c).elim
  have hef_toFinset : ef.toFinset = fanFaces := by
    ext tr; rw [List.mem_toFinset, hfanFaces_mem]
    constructor
    · intro hmem; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨k, by omega, ?_⟩
      rw [hef_tri k hk (by omega)]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    · rintro ⟨k, hk, htr⟩
      refine List.mem_iff_getElem.mpr ⟨k, by omega, Subtype.ext ?_⟩
      rw [hef_tri k (by omega) hk, htr]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  obtain ⟨hext_fan, hFA_cog, hFA_conn, hFA_side_e0, hFA_side_et, hFA_rims, hGfan_adj⟩ :=
    cappedFan_with_splitLastFace_props dx e_nodes ef (by omega) (by omega) he_nodup hef_nodup hdx_not_e hef_tri
  let FA := cappedRimFan dx e_nodes ef (ef.length - 1) (by omega) (by omega) ⊔
    (singleEdgeGraph (origVert dx) (origVert (e_nodes[ef.length]'(by omega))) ⊔
     triangleCap (origVert dx) (origVert (e_nodes[ef.length]'(by omega))) (fVert (ef[ef.length - 1]'(by omega))))
  let FB := pendantStar (origVert dx) ef (ef.length - 1) (by omega) ⊔
    singleEdgeGraph (origVert (e_nodes[ef.length - 1]'(by omega))) (fVert (ef[ef.length - 1]'(by omega))) ⊔
    singleEdgeGraph (origVert (e_nodes[ef.length - 1]'(by omega))) (origVert (e_nodes[ef.length]'(by omega)))
  let Gfan := cappedRimFanBase dx e_nodes (ef.length - 1) (by omega) ⊔
    singleEdgeGraph dx (e_nodes[ef.length]'(by omega)) ⊔
    singleEdgeGraph (e_nodes[ef.length - 1]'(by omega)) (e_nodes[ef.length]'(by omega))
  let Vfan : Finset V := insert dx e_nodes.toFinset
  have hVfan_sub : Vfan ⊆ W_top.verts := by
    intro u hu; simp only [Vfan, Finset.mem_insert, List.mem_toFinset] at hu
    rcases hu with rfl | hu
    · exact W_top.outerCycle_subset_verts (by rw [← hdx_get]; exact List.mem_toFinset.mpr (List.get_mem _ _))
    · exact (W_top.hsupp ((he_all_nbrs u).mpr hu)).2
  have hVtop_union : Vfan ∪ T1_raw.verts = W_top.verts := by
    rw [hT1_raw_verts]; ext u; simp only [Finset.mem_union, Finset.mem_erase, Vfan, Finset.mem_insert]
    exact ⟨by rintro (hu | ⟨_, hu⟩); exact hVfan_sub (by simpa [Vfan] using hu); exact hu,
           fun hu => by by_cases h : u = dx; exact Or.inl (Or.inl h); exact Or.inr ⟨h, hu⟩⟩
  have hGtop_union : Gfan ⊔ T1_raw.G = W_top.G := by
    ext u v; rw [SimpleGraph.sup_adj, hT1_raw_G]
    rw [hGfan_adj]; simp only [deleteVert]
    constructor
    · rintro ((⟨k, hk, he⟩ | ⟨k, hk, he⟩) | ⟨h, _, _⟩)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he_spoke k hk
        · exact (he_spoke k hk).symm
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he_rim k hk
        · exact (he_rim k hk).symm
      · exact h
    · intro huv
      by_cases hu : u = dx
      · subst hu; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((he_all_nbrs v).mp huv)
        exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
      · by_cases hv : v = dx
        · subst hv; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((he_all_nbrs u).mp huv.symm)
          exact Or.inl (Or.inl ⟨k, hk, Sym2.eq_swap⟩)
        · exact Or.inr ⟨huv, hu, hv⟩
  have he_et_eq : e_nodes[ef.length]'(by omega) = ay := by rw [← he_end']; congr 1
  have hA1_lastRim : A1.Adj (origVert (e_nodes[ef.length - 1]'(by omega))) (origVert (e_nodes[ef.length]'(by omega))) := by
    have h0 := h1.ha12_side.1
    simp only [a1', List.getElem_cons_zero, List.getElem_cons_succ] at h0
    simp_rw [show e_nodes.length - 2 = ef.length - 1 by omega, show e_nodes.length - 1 = ef.length by omega] at h0
    exact h0
  have hext_top : ExtendableStellation W_top.G W_top.verts W_top.innerFaces (FA ⊔ B1) (FB ⊔ A1) := by
    rw [hef_toFinset] at hext_fan
    apply hext_fan.of_union hext1.symm hGtop_union hVtop_union hT1_raw_disj.symm
      (by rw [Finset.union_comm, hT1_raw_union])
    intro u v hfan_uv hT1_uv
    rw [hGfan_adj] at hfan_uv; rw [hT1_raw_G] at hT1_uv
    rcases hfan_uv with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
    · exfalso; rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT1_uv.2.1 rfl
      · exact hT1_uv.2.2 rfl
    · by_cases hkl : k + 1 < ef.length
      · have hB1_rim : B1.Adj (origVert (e_nodes[k]'(by omega))) (origVert (e_nodes[k + 1]'hk)) := by
          have hbr := h1.hc_bridges k (by simp [c1']; omega)
          simpa only [c1', List.getElem_dropLast] using hbr.1
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ => hB1_rim, fun _ => hFA_rims k hkl⟩
        · exact ⟨fun _ => hB1_rim.symm, fun _ => (hFA_rims k hkl).symm⟩
      · have hk_eq : k = ef.length - 1 := by omega
        subst hk_eq
        simp_rw [show ef.length - 1 + 1 = ef.length by omega] at he
        have hnot_B1 : ¬ B1.Adj (origVert (e_nodes[ef.length - 1]'(by omega))) (origVert (e_nodes[ef.length]'(by omega))) :=
          hext1.not_adj_right_of_left hA1_lastRim
        have hnot_FA : ¬ FA.Adj (origVert (e_nodes[ef.length - 1]'(by omega))) (origVert (e_nodes[ef.length]'(by omega))) :=
          hext_fan.not_adj_left_of_right (Or.inr (singleEdgeGraph_self_adj (fun h => by
            have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
              (Sum.inl.inj h : e_nodes.get ⟨ef.length - 1, by omega⟩ = e_nodes.get ⟨ef.length, by omega⟩))
            dsimp at hfin; omega)))
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h => (hnot_FA h).elim, fun h => (hnot_B1 h).elim⟩
        · exact ⟨fun h => (hnot_FA h.symm).elim, fun h => (hnot_B1 h.symm).elim⟩
  have hext : ExtendableStellation T_cur.G T_cur.verts T_cur.innerFaces ((A' ⊔ FA) ⊔ B1) ((B' ⊔ FB) ⊔ A1) := by
    have hcomb := hext'.of_union hext_top (by rw [sup_comm, hsup])
      (by rw [Finset.union_comm, hverts_union]) hfaces_disj.symm
      (by rw [Finset.union_comm, hfaces_union]) (by
        intro u v h2uv h1uv
        have hu_in : u ∈ ({dx, aw} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨(W_top.hsupp h1uv).1, (W2.hsupp h2uv).1⟩
        have hv_in : v ∈ ({dx, aw} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨(W_top.hsupp h1uv).2, (W2.hsupp h2uv).2⟩
        have hne_uv : u ≠ v := W_top.G.ne_of_adj h1uv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
        have hA'_dxaw : A'.Adj (origVert dx) (origVert aw) := h'.hdx_ay_side.1
        have hFA_dxaw : FA.Adj (origVert dx) (origVert aw) := he_start' ▸ hFA_side_e0.1
        rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
        · exact (hne_uv rfl).elim
        · exact ⟨fun _ => Or.inl hFA_dxaw, fun _ => hA'_dxaw⟩
        · exact ⟨fun _ => Or.inl hFA_dxaw.symm, fun _ => hA'_dxaw.symm⟩
        · exact (hne_uv rfl).elim)
    have hA_assoc : A' ⊔ (FA ⊔ B1) = (A' ⊔ FA) ⊔ B1 := (sup_assoc _ _ _).symm
    have hB_assoc : B' ⊔ (FB ⊔ A1) = (B' ⊔ FB) ⊔ A1 := (sup_assoc _ _ _).symm
    rw [hA_assoc, hB_assoc] at hcomb; exact hcomb
  -- Glue `A = (A' ⊔ FA) ⊔ B1`!
  let S' : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  let Sfan : Set (StellVert V) := (stellVerts Vfan fanFaces : Set (StellVert V))
  let S1_raw : Set (StellVert V) := (stellVerts T1_raw.verts T1_raw.innerFaces : Set (StellVert V))
  have hFA_supp : SupportedOn FA Sfan := by dsimp only [Sfan]; rw [← hef_toFinset]; exact hext_fan.hsuppA
  have hFA_conn' : ConnectedOn FA Sfan := by dsimp only [Sfan]; rw [← hef_toFinset]; exact hFA_conn
  have hS'_inter_Sfan : S' ∩ Sfan = {origVert dx, origVert aw} := by
    have hdisj_f : Disjoint W2.innerFaces fanFaces :=
      Finset.disjoint_of_subset_right (by rw [← hT1_raw_union]; exact Finset.subset_union_right) hfaces_disj.symm
    rw [← Finset.coe_inter, stellVerts_inter_of_disj_faces hdisj_f]
    have hV_inter : W2.verts ∩ Vfan = {dx, aw} := by
      ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu2, huF⟩
        have hmem : u ∈ ({dx, aw} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨hVfan_sub huF, hu2⟩
        simpa using hmem
      · rintro (rfl | rfl)
        · exact ⟨(Finset.mem_inter.mp (hverts_inter'.symm ▸ (by simp : dx ∈ ({dx, aw} : Finset V)))).2, Finset.mem_insert_self _ _⟩
        · refine ⟨(Finset.mem_inter.mp (hverts_inter'.symm ▸ (by simp : aw ∈ ({dx, aw} : Finset V)))).2, ?_⟩
          rw [← he_start']; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem _))
    rw [hV_inter]; ext z; cases z <;> simp
  have hA_mid_cog : IsCOG (A' ⊔ FA) :=
    h'.hA_cog.twoSum_side hFA_cog hext'.hsuppA hFA_supp hS'_inter_Sfan.subset h'.hdx_ay_side (he_start' ▸ hFA_side_e0)
  have hA_mid_supp : SupportedOn (A' ⊔ FA) (S' ∪ Sfan) := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (hext'.hsuppA h).1, Or.inl (hext'.hsuppA h).2⟩
    · exact ⟨Or.inr (hFA_supp h).1, Or.inr (hFA_supp h).2⟩
  have hdx_S' : origVert dx ∈ S' := (hS'_inter_Sfan.symm ▸ Set.mem_insert _ _).1
  have haw_S' : origVert aw ∈ S' := (hS'_inter_Sfan.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)).1
  have hA_mid_conn : ConnectedOn (A' ⊔ FA) (S' ∪ Sfan) :=
    ConnectedOn.of_sup_overlap (by have h0 := h'.hA_conn; rw [hT_V, hT_F] at h0; exact h0) hFA_conn'
      hdx_S' (hS'_inter_Sfan.symm ▸ Set.mem_insert _ _).2
  have hB1_2c : HasTwoCompsSep B1 S1_raw (origVert ay) (origVert aw) := by
    have h0 := h1.hB_2comp; rw [hT1_V, hT1_F] at h0
    have hb0 : b1'[0]'(by simp [b1']; omega) = ay := by simp [b1', ay]
    have hbl : b1'[b1'.length - 1]'(by simp [b1']; omega) = aw := by
      simp only [b1', List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
      congr 1; omega
    rwa [hb0, hbl] at h0
  let Pu : List (StellVert V) := [origVert ay]
  let Pv : List (StellVert V) := e_nodes.dropLast.map origVert
  have hSmid_inter_S1 : (S' ∪ Sfan) ∩ S1_raw = (Pu.toFinset : Set (StellVert V)) ∪ (Pv.toFinset : Set (StellVert V)) := by
    have hSmid_eq : S' ∪ Sfan = (stellVerts (W2.verts ∪ Vfan) (W2.innerFaces ∪ fanFaces) : Set (StellVert V)) := by
      rw [← Finset.coe_union, stellVerts_union]
    have hdisj_f : Disjoint (W2.innerFaces ∪ fanFaces) T1_raw.innerFaces := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right (by rw [← hT1_raw_union]; exact Finset.subset_union_left)
          hfaces_disj.symm, hT1_raw_disj.symm⟩
    rw [hSmid_eq, ← Finset.coe_inter, stellVerts_inter_of_disj_faces hdisj_f]
    ext z; cases z with
    | inr f => simp only [Pu, Pv, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, Set.mem_union, List.mem_toFinset, List.mem_singleton,
        List.mem_map, or_self]
    | inl u =>
      simp only [Pu, Pv, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, exists_eq_right, Set.mem_union, List.mem_toFinset, List.mem_singleton,
        List.mem_map, Finset.mem_inter, Finset.mem_union, hT1_raw_verts, Finset.mem_erase,
        Vfan, Finset.mem_insert]
      constructor
      · rintro ⟨hu2 | (rfl | hue), hu_ne, hu_top⟩
        · have hu_in : u ∈ ({dx, aw} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨hu_top, hu2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          rcases hu_in with rfl | rfl
          · exact (hu_ne rfl).elim
          · right; refine List.mem_iff_getElem.mpr ⟨0, by simp; omega, ?_⟩
            simp only [List.getElem_dropLast]; exact he_start'
        · exact (hu_ne rfl).elim
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hue
          by_cases hkl : k = e_nodes.length - 1
          · subst hkl; exact Or.inl he_end'
          · right; refine List.mem_iff_getElem.mpr ⟨k, by simp; omega, ?_⟩
            simp only [List.getElem_dropLast]
      · rintro (rfl | hue)
        · refine ⟨Or.inr (Or.inr (he_end' ▸ List.getElem_mem _)), fun h => hdx_not_e (h ▸ (he_end' ▸ List.getElem_mem _)),
            hVfan_sub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (he_end' ▸ List.getElem_mem _)))⟩
        · have hue' : u ∈ e_nodes := List.dropLast_subset _ hue
          exact ⟨Or.inr (Or.inr hue'), fun h => hdx_not_e (h ▸ hue'),
            hVfan_sub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hue'))⟩
  have hPv_nodup : Pv.Nodup := List.Nodup.map Sum.inl_injective (he_nodup.sublist (List.dropLast_sublist _))
  have hA_all := hA_mid_cog.glue_twoComp_bridgePaths h1.hB_cog hA_mid_supp hext1.hsuppB
    hA_mid_conn hB1_2c Pu Pv (by simp [Pu]) (by simp [Pv]; omega) (by simp [Pu]) hPv_nodup
    (by simp [Pu]) (by simp [Pv, he_start']) hSmid_inter_S1
    (fun k hk => by simp [Pu] at hk)
    (fun k hk => by simp [Pu] at hk)
    (fun k hk => by
      simp only [Pv, List.length_map, List.length_dropLast] at hk
      simp only [Pv, List.getElem_map, List.getElem_dropLast]
      exact Or.inr (hFA_rims k (by omega)))
    (fun k hk => by
      simp only [Pv, List.length_map, List.length_dropLast] at hk
      simp only [Pv, List.getElem_map, List.getElem_dropLast]
      have hbr := h1.hc_bridges k (by simp [c1']; omega)
      simpa only [c1', List.getElem_dropLast] using hbr)
  have hS_all_eq : (S' ∪ Sfan) ∪ S1_raw = (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
    rw [← Finset.coe_union, stellVerts_union, ← Finset.coe_union, stellVerts_union,
        Finset.union_assoc W2.verts, hVtop_union, Finset.union_comm W2.verts, hverts_union,
        Finset.union_assoc W2.innerFaces, Finset.union_comm fanFaces, hT1_raw_union,
        Finset.union_comm W2.innerFaces, hfaces_union]
  -- Glue `B = (B' ⊔ FB) ⊔ A1` via ONE `oneSum` at `{origVert aw}`!
  let et1 := e_nodes[ef.length - 1]'(by omega)
  let ft1 := ef[ef.length - 1]'(by omega)
  let BL := B' ⊔ pendantStar (origVert dx) ef (ef.length - 1) (by omega)
  let BR := A1 ⊔ singleEdgeGraph (origVert et1) (fVert ft1)
  have hB_regroup : (B' ⊔ FB) ⊔ A1 = BL ⊔ BR := by
    have hle : singleEdgeGraph (origVert et1) (origVert (e_nodes[ef.length]'(by omega))) ≤ A1 := fun a b hab => by
      rcases hab.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hA1_lastRim
      · exact hA1_lastRim.symm
    calc (B' ⊔ FB) ⊔ A1
        = BL ⊔ ((A1 ⊔ singleEdgeGraph (origVert et1) (origVert (e_nodes[ef.length]'(by omega)))) ⊔
            singleEdgeGraph (origVert et1) (fVert ft1)) := by simp only [FB, BL]; ac_rfl
      _ = BL ⊔ BR := by rw [sup_eq_left.mpr hle]
  have hef_fresh_S' : ∀ (k : ℕ) (hk : k < ef.length), fVert (ef[k]'hk) ∉ S' := fun k hk hmem => by
    simp only [S', Finset.mem_coe, fVert_mem_stellVerts] at hmem
    have hkf : ef[k]'hk ∈ W_top.innerFaces := by
      rw [← hT1_raw_union]; exact Finset.mem_union_right _ (hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk))
    exact Finset.disjoint_left.mp hfaces_disj hkf hmem
  have hB'_2c : HasTwoCompsSep B' S' (origVert (b_path[0]'(by omega)))
      (origVert (b_path[b_path.length - 1]'(by omega))) := by
    have h0 := h'.hB_2comp; rw [hT_V, hT_F] at h0; exact h0
  have hBL := h'.hB_cog.attachPendantStar hext'.hsuppB hdx_S' hB'_2c ef hef_nodup hef_fresh_S'
    (ef.length - 1) (by omega)
  have het1_S1 : origVert et1 ∈ S1_raw := by
    simp only [S1_raw, Finset.mem_coe, origVert_mem_stellVerts, hT1_raw_verts, Finset.mem_erase]
    exact ⟨fun h => hdx_not_e (h ▸ List.getElem_mem _),
      hVfan_sub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem _)))⟩
  have hft1_not_S1 : fVert ft1 ∉ S1_raw := fun hmem => by
    simp only [S1_raw, Finset.mem_coe, fVert_mem_stellVerts] at hmem
    exact Finset.disjoint_left.mp hT1_raw_disj hmem (hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _))
  have hBR := h1.hA_cog.attachPendantEdge hext1.hsuppA het1_S1 hft1_not_S1
  let SL := S' ∪ pendantStarVerts ef (ef.length - 1)
  let SR := S1_raw ∪ {fVert ft1}
  have hBR_supp : SupportedOn BR SR := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (hext1.hsuppA h).1, Or.inl (hext1.hsuppA h).2⟩
    · exact singleEdgeGraph_supportedOn (Or.inl het1_S1) (Or.inr rfl) h
  have hBR_conn : ConnectedOn BR SR := by
    have hU : SR = S1_raw ∪ {origVert et1, fVert ft1} := by
      ext z; simp only [SR, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      exact ⟨by rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr rfl),
             by rintro (h | rfl | rfl); exact Or.inl h; exact Or.inl het1_S1; exact Or.inr rfl⟩
    rw [hU]
    exact ConnectedOn.of_sup_overlap (by have h0 := h1.hA_conn; rw [hT1_V, hT1_F] at h0; exact h0)
      (singleEdge_connectedOn Sum.inl_ne_inr) het1_S1 (Or.inl rfl)
  have hSL_inter_SR : SL ∩ SR = {origVert aw} := by
    ext z; cases z with
    | inr f =>
      simp only [SL, SR, pendantStarVerts, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, reduceCtorEq, iff_false, not_and]
      rintro (hf' | ⟨k, hk, hkt, hEq⟩) (hf1 | hEq2)
      · simp only [S', S1_raw, Finset.mem_coe, fVert_mem_stellVerts] at hf' hf1
        exact Finset.disjoint_left.mp hfaces_disj (by rw [← hT1_raw_union]; exact Finset.mem_union_left _ hf1) hf'
      · have hf_eq2 : f = ft1 := Sum.inr.inj hEq2; subst hf_eq2; exact hef_fresh_S' (ef.length - 1) (by omega) hf'
      · have hf_eq_k : f = ef[k]'hk := Sum.inr.inj hEq; subst hf_eq_k
        simp only [S1_raw, Finset.mem_coe, fVert_mem_stellVerts] at hf1
        exact Finset.disjoint_left.mp hT1_raw_disj hf1 (hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk))
      · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hef_nodup)
          (Sum.inr.inj (hEq.symm.trans hEq2) : ef.get ⟨k, hk⟩ = ef.get ⟨ef.length - 1, by omega⟩))
        dsimp at hfin; omega
    | inl u =>
      simp only [SL, SR, pendantStarVerts, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, reduceCtorEq, and_false, exists_false, or_false,
        S', S1_raw, Finset.mem_coe, origVert_mem_stellVerts, hT1_raw_verts, Finset.mem_erase, Sum.inl.injEq]
      constructor
      · rintro ⟨hu2, hu_ne, hu_top⟩
        have hu_in : u ∈ ({dx, aw} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨hu_top, hu2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with rfl | rfl
        · exact (hu_ne rfl).elim
        · rfl
      · rintro rfl
        exact ⟨(Finset.mem_inter.mp (hverts_inter'.symm ▸ (by simp : aw ∈ ({dx, aw} : Finset V)))).2,
          (T_cur.G.ne_of_adj hadj).symm, (Finset.mem_inter.mp (hverts_inter'.symm ▸ (by simp : aw ∈ ({dx, aw} : Finset V)))).1⟩
  have hSL_union_SR : SL ∪ SR = (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
    ext z; cases z with
    | inl u =>
      simp only [SL, SR, pendantStarVerts, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        reduceCtorEq, and_false, exists_false, or_false, S', S1_raw, Finset.mem_coe,
        origVert_mem_stellVerts, hT1_raw_verts, Finset.mem_erase, ← hverts_union, Finset.mem_union]
      constructor
      · rintro (h | ⟨_, h⟩); exact Or.inr h; exact Or.inl h
      · rintro (h | h)
        · by_cases hu : u = dx
          · subst hu; exact Or.inl (Finset.mem_inter.mp (hverts_inter'.symm ▸ (by simp : dx ∈ ({dx, aw} : Finset V)))).2
          · exact Or.inr ⟨hu, h⟩
        · exact Or.inl h
    | inr f =>
      simp only [SL, SR, pendantStarVerts, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        S', S1_raw, Finset.mem_coe, fVert_mem_stellVerts, Sum.inr.injEq,
        ← hfaces_union, ← hT1_raw_union, ← hef_toFinset, Finset.mem_union, List.mem_toFinset,
        List.mem_iff_getElem]
      constructor
      · rintro ((h | ⟨k, hk, _, rfl⟩) | (h | rfl))
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨ef.length - 1, by omega, rfl⟩)
      · rintro ((h | ⟨k, hk, rfl⟩) | h)
        · exact Or.inr (Or.inl h)
        · by_cases hk_last : k = ef.length - 1
          · subst hk_last; exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr ⟨k, hk, by omega, rfl⟩)
        · exact Or.inl (Or.inl h)
  have hB_cog : IsCOG ((B' ⊔ FB) ⊔ A1) := by
    rw [hB_regroup]; exact hBL.1.oneSum hBR.1 hBL.2.1 hBR_supp hSL_inter_SR.subset
  have hB_2comp : HasTwoCompsSep ((B' ⊔ FB) ⊔ A1) (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V))
      (origVert (b_path[0]'(by omega))) (origVert (b_path[b_path.length - 1]'(by omega))) := by
    rw [hB_regroup, ← hSL_union_SR]
    exact hBL.2.2.1.oneSum_left hBL.2.1 hBR_supp hSL_inter_SR hBR_conn
  -- Bridge preservation helper in `A' ⊔ FA` (shared edge is `s(origVert dx, origVert aw)`)
  have hbr_A : ∀ {u v : V}, s(u, v) ≠ s(dx, aw) →
      IsCOGBridge A' (origVert u) (origVert v) → IsCOGBridge ((A' ⊔ FA) ⊔ B1) (origVert u) (origVert v) := by
    intro u v hne_uv hbr
    apply hA_all.2.2.2 _ _
    exact hbr.twoSum_side_left_of_ne hext'.hsuppA hFA_supp hS'_inter_Sfan h'.hdx_ay_side.1
      (fun h => hne_uv (by
        rcases Sym2.eq_iff.mp h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Sum.inl.inj h1', Sum.inl.inj h2'⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Sum.inl.inj h1', Sum.inl.inj h2'⟩)))
  refine ⟨(A' ⊔ FA) ⊔ B1, (B' ⊔ FB) ⊔ A1,
    ⟨hext, hA_all.1, hB_cog, hS_all_eq ▸ hA_all.2.1, hB_2comp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply hbr_A _ h'.ha1_ds_bridge
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxD (d_path.length - 1) (by omega) (by omega)).trans (h.trans hiv_get.symm)))
      simp only [iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at hfin; omega
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        (pre.get_idxA0.trans (h.trans hiv_get.symm)))
      simp only [iv, Prop14Preconds.idxA0, Prop14Preconds.idxA] at hfin; omega
  · intro i hi hix
    apply hbr_A _ (h'.hd_bridges i hi hix)
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxD (i + 1) (by omega) hi).trans (h.trans hiv_get.symm)))
      simp only [iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at hfin; omega
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxD i hix (by omega)).trans (h.trans hiv_get.symm)))
      simp only [iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at hfin; omega
  · apply hA_all.2.2.1 _ _
    have hside_dxay : IsSide FA (origVert dx) (origVert ay) := by
      have h0 : IsSide FA (origVert dx) (origVert (e_nodes[ef.length]'(by omega))) := hFA_side_et
      rwa [he_et_eq] at h0
    exact hside_dxay.twoSum_side_right_of_ne hext'.hsuppA hFA_supp hS'_inter_Sfan (he_start' ▸ hFA_side_e0.1)
      (fun heq => by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
            ((pre.get_idxA y le_rfl hy).trans ((Sum.inl.inj h).trans hiv_get.symm)))
          simp only [iv, Prop14Preconds.idxA] at hfin; omega
        · exact (T_cur.G.ne_of_adj hadj) (Sum.inl.inj h))
  · intro i hi hiy; rw [hB_regroup]
    by_cases hiw : i < w
    · have hbr := h1.hb_bridges (i - y) (by simp [b1']; omega)
      simp only [b1', List.getElem_take, List.getElem_drop] at hbr
      simp_rw [show y + (i - y) = i by omega, show y + (i - y + 1) = i + 1 by omega] at hbr
      exact (hBR.2.2.2 _ _ hbr).oneSum_right hBL.2.1 hBR_supp hSL_inter_SR
    · exact (hBL.2.2.2.2.1 _ _ (h'.ha_bridges i hi (by omega))).oneSum_left hBL.2.1 hBR_supp hSL_inter_SR
  · intro j hj
    apply hbr_A _ (h'.hb_bridges j hj)
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxB j (by omega)).trans (h.trans hiu_get.symm)))
      simp only [iu, Prop14Preconds.idxB, Prop14Preconds.idxD] at hfin; omega
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxB (j + 1) hj).trans (h.trans hiu_get.symm)))
      simp only [iu, Prop14Preconds.idxB, Prop14Preconds.idxD] at hfin; omega
  · intro k hk; rw [hB_regroup]
    exact (hBL.2.2.2.2.1 _ _ (h'.hc_bridges k hk)).oneSum_left hBL.2.1 hBR_supp hSL_inter_SR

/-! ### Case 2.2.4 (`0 < x`, `z = x - 1`, and `y < w < a_path.length`, Double Fan Peel) -/

private lemma case224_tb1 (T_cur W_top W_mid T1_raw T1 : WTriangulation V)
    {a_path b_path c_path d_path : List V} {x y w : ℕ}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)
    (hx_pos : 0 < x) (hyw : y < w) (hw : w < a_path.length)
    (e_nodes g_nodes : List V) (he_len3 : 3 ≤ e_nodes.length) (hg_len2 : 2 ≤ g_nodes.length)
    (he_start : e_nodes[0]'(by omega) = a_path[w]'hw)
    (hg_start : g_nodes[0]'(by omega) = e_nodes[e_nodes.length - 2]'(by omega))
    (hg_end : g_nodes[g_nodes.length - 1]'(by omega) = a_path[y]'pre.hy)
    (he_chordless : ∀ (a b : ℕ) (hb : b < e_nodes.length) (_hab : a + 2 ≤ b),
      ¬ W_top.G.Adj (e_nodes[a]'(by omega)) (e_nodes[b]'hb))
    (hg_chordless : ∀ (a b : ℕ) (hb : b < g_nodes.length) (_hab : a + 2 ≤ b),
      ¬ W_mid.G.Adj (g_nodes[a]'(by omega)) (g_nodes[b]'hb))
    (hWtop_outer : W_top.outerCycle =
      T_cur.outerArc (pre.idxD x le_rfl pre.hx) (pre.idxA w (by omega) hw) ++
      [d_path[x - 1]'(by have := pre.hx; omega)])
    (hWtop_le : W_top.G ≤ T_cur.G)
    (hWmid_outer : W_mid.outerCycle =
      [d_path[x]'pre.hx] ++ (a_path.drop y).take (w - y + 1) ++ pathInterior e_nodes)
    (hWmid_G : W_mid.G = deleteVert W_top.G (d_path[x - 1]'(by have := pre.hx; omega)))
    (hT1_raw_outer : T1_raw.outerCycle =
      W_mid.outerArc (cycNext W_mid.houter_len ⟨0, by have := W_mid.houter_len; omega⟩)
        (cycPrev W_mid.houter_len ⟨0, by have := W_mid.houter_len; omega⟩) ++ pathInterior g_nodes)
    (hT1_raw_G : T1_raw.G = deleteVert W_mid.G (d_path[x]'pre.hx))
    (hT1_G : T1.G = T1_raw.G)
    (hT1_len : T1.outerCycle.length = T1_raw.outerCycle.length)
    (hT1_get : ∀ (m : ℕ) (hm : m < T1.outerCycle.length),
      T1.outerCycle[m]'hm =
        T1_raw.outerCycle[(T1_raw.outerCycle.length - (g_nodes.length - 1) + m) %
          T1_raw.outerCycle.length]'(Nat.mod_lt _ (by have := T1_raw.houter_len; omega))) :
    IsThreeBoundary T1
      g_nodes
      ((a_path.drop y).take (w - y + 1))
      e_nodes.dropLast := by
  have ha := pre.ha_len; have hx := pre.hx; have hy := pre.hy
  have hWmid_len : W_mid.outerCycle.length = 1 + (w - y + 1) + (e_nodes.length - 2) := by
    rw [hWmid_outer, List.length_append, List.length_append, List.length_singleton,
      List.length_take, List.length_drop, pathInterior_length (by omega)]; omega
  let iv0 : Fin W_mid.outerCycle.length := ⟨0, by omega⟩
  have hnext : cycNext W_mid.houter_len iv0 = ⟨1, by omega⟩ := by
    apply Fin.ext; simp only [cycNext, iv0, hWmid_len]; exact Nat.mod_eq_of_lt (by omega)
  have hprev : cycPrev W_mid.houter_len iv0 = ⟨(w - y + 1) + (e_nodes.length - 2), by omega⟩ := by
    apply Fin.ext; simp only [cycPrev, iv0, hWmid_len, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hd_arc : outerDist (cycNext W_mid.houter_len iv0) (cycPrev W_mid.houter_len iv0) =
      (w - y) + (e_nodes.length - 2) := by
    rw [hnext, hprev]; unfold outerDist; dsimp
    have h1 : w - y + 1 + (e_nodes.length - 2) + W_mid.outerCycle.length - 1 =
        (w - y + (e_nodes.length - 2)) + W_mid.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hraw_eq : T1_raw.outerCycle =
      ((a_path.drop y).take (w - y + 1) ++ pathInterior e_nodes) ++ pathInterior g_nodes := by
    change T1_raw.outerCycle = W_mid.outerArc (cycNext W_mid.houter_len iv0)
      (cycPrev W_mid.houter_len iv0) ++ pathInterior g_nodes at hT1_raw_outer
    rw [hT1_raw_outer]; congr 1
    apply List.ext_getElem
    · rw [W_mid.outerArc_length, hd_arc, List.length_append, List.length_take, List.length_drop,
        pathInterior_length (by omega)]; omega
    · intro k hk1 hk2
      rw [W_mid.outerArc_getElem, List.get_eq_getElem]
      have hk_lt : k < (w - y + 1) + (e_nodes.length - 2) := by rw [W_mid.outerArc_length, hd_arc] at hk1; omega
      have hmod : ((cycNext W_mid.houter_len iv0).val + k) % W_mid.outerCycle.length = 1 + k := by
        rw [hnext]; dsimp; exact Nat.mod_eq_of_lt (by omega)
      simp_rw [hmod, hWmid_outer]
      simp_rw [List.append_assoc, List.singleton_append, show 1 + k = k + 1 by omega]; rw [List.getElem_cons_succ]
  have hraw_len : T1_raw.outerCycle.length = (w - y + 1) + (e_nodes.length - 2) + (g_nodes.length - 2) := by
    rw [hraw_eq, List.length_append, List.length_append, List.length_take, List.length_drop,
      pathInterior_length (by omega), pathInterior_length (by omega)]; omega
  let a1' := g_nodes
  let b1' := (a_path.drop y).take (w - y + 1)
  let c1' := e_nodes.dropLast
  have hT1_outer : T1.outerCycle = a1'.dropLast ++ b1'.dropLast ++ c1'.dropLast := by
    apply List.ext_getElem
    · simp only [hT1_len, hraw_len, List.length_append, List.length_dropLast, List.length_take,
        List.length_drop, a1', b1', c1']; omega
    · intro m hm1 hm2
      rw [hT1_get m hm1]
      have hm_lt : m < (w - y + 1) + (e_nodes.length - 2) + (g_nodes.length - 2) := by omega
      by_cases h0 : m = 0
      · subst h0
        have hpos : (T1_raw.outerCycle.length - (g_nodes.length - 1) + 0) % T1_raw.outerCycle.length =
            (w - y + 1) + (e_nodes.length - 3) := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hpos, hraw_eq]
        rw [List.getElem_append_left (by rw [List.length_append, pathInterior_length (by omega)]; simp only [List.length_take, List.length_drop]; omega),
            List.getElem_append_right (by simp only [List.length_take, List.length_drop]; omega),
            pathInterior_getElem (by omega)]
        rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast,
              List.length_take, List.length_drop]; omega),
            List.getElem_append_left (by simp only [a1', List.length_dropLast]; omega),
            List.getElem_dropLast]
        rw [hg_start]; congr 1; simp only [List.length_take, List.length_drop]; omega
      · by_cases h1 : m < g_nodes.length - 1
        · have hpos : (T1_raw.outerCycle.length - (g_nodes.length - 1) + m) % T1_raw.outerCycle.length =
              (w - y + 1) + (e_nodes.length - 2) + (m - 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp_rw [hpos, hraw_eq]
          rw [List.getElem_append_right (by rw [List.length_append, pathInterior_length (by omega)]; simp only [List.length_take, List.length_drop]; omega),
              pathInterior_getElem (by omega)]
          rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast,
                List.length_take, List.length_drop]; omega),
              List.getElem_append_left (by simp only [a1', List.length_dropLast]; omega),
              List.getElem_dropLast]
          congr 1; rw [List.length_append, pathInterior_length (by omega)]; simp only [List.length_take, List.length_drop]; omega
        · have hpos : (T1_raw.outerCycle.length - (g_nodes.length - 1) + m) % T1_raw.outerCycle.length =
              m - (g_nodes.length - 1) := by
            have : T1_raw.outerCycle.length - (g_nodes.length - 1) + m =
                (m - (g_nodes.length - 1)) + T1_raw.outerCycle.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp_rw [hpos, hraw_eq]
          let r := m - (g_nodes.length - 1)
          change (((a_path.drop y).take (w - y + 1) ++ pathInterior e_nodes) ++ pathInterior g_nodes)[r]'_ = _
          by_cases h2 : r < w - y
          · rw [List.getElem_append_left (by rw [List.length_append, pathInterior_length (by omega)]; simp only [List.length_take, List.length_drop]; dsimp [r]; omega),
                List.getElem_append_left (by simp only [List.length_take, List.length_drop]; dsimp [r]; omega),
                List.getElem_take, List.getElem_drop]
            rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast,
                  List.length_take, List.length_drop]; dsimp [r] at h2; omega),
                List.getElem_append_right (by simp only [a1', List.length_dropLast]; omega),
                List.getElem_dropLast, List.getElem_take, List.getElem_drop]
            congr 1; simp only [a1', r, List.length_dropLast]
          · by_cases h3 : r = w - y
            · rw [List.getElem_append_left (by rw [List.length_append, pathInterior_length (by omega)]; simp only [List.length_take, List.length_drop]; dsimp [r]; omega),
                  List.getElem_append_left (by simp only [List.length_take, List.length_drop]; dsimp [r]; omega),
                  List.getElem_take, List.getElem_drop]
              rw [List.getElem_append_right (by simp only [a1', b1', List.length_append, List.length_dropLast,
                    List.length_take, List.length_drop]; dsimp [r] at h3; omega),
                  List.getElem_dropLast, List.getElem_dropLast]
              simp_rw [show m - (a1'.dropLast ++ b1'.dropLast).length = 0 by
                simp only [a1', b1', List.length_append, List.length_dropLast, List.length_take,
                  List.length_drop]; dsimp [r] at h3; omega]
              rw [he_start]; congr 1; dsimp [r] at h3; omega
            · rw [List.getElem_append_left (by rw [List.length_append, pathInterior_length (by omega)]; simp only [List.length_take, List.length_drop]; dsimp [r]; omega),
                  List.getElem_append_right (by simp only [List.length_take, List.length_drop]; dsimp [r]; omega),
                  pathInterior_getElem (by omega)]
              rw [List.getElem_append_right (by simp only [a1', b1', List.length_append, List.length_dropLast,
                    List.length_take, List.length_drop]; dsimp [r] at h2 h3; omega),
                  List.getElem_dropLast, List.getElem_dropLast]
              congr 1; simp only [a1', b1', r, List.length_append, List.length_dropLast, List.length_take,
                List.length_drop]; omega
  exact
    { ha_len := hg_len2
      hb_len := by simp; omega
      hc_len := by simp; omega
      hab_end := by
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
        exact hg_end
      hbc_end := by
        simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop, List.getElem_dropLast]
        rw [he_start]; congr 1; omega
      hca_end := by
        simp only [List.length_dropLast, List.getElem_dropLast]
        rw [hg_start]; congr 1
      houter := hT1_outer
      ha_chordless := fun i j hj hab hadj =>
        hg_chordless i j hj hab (hT1_raw_G ▸ (hT1_G ▸ hadj)).1
      hb_chordless := fun i j hj hab hadj => by
        have hT : T_cur.G.Adj _ _ := hWtop_le (hWmid_G ▸ (hT1_raw_G ▸ (hT1_G ▸ hadj)).1).1
        simp only [List.getElem_take, List.getElem_drop] at hT
        exact pre.ha_chordless (y + i) (y + j) (by simp at hj; omega) (by omega) (by omega) hT
      hc_chordless := fun i j hj hab hadj => by
        have hW : W_top.G.Adj _ _ := (hWmid_G ▸ (hT1_raw_G ▸ (hT1_G ▸ hadj)).1).1
        simp only [List.getElem_dropLast] at hW
        exact he_chordless i j (by simp at hj; omega) hab hW }

set_option maxHeartbeats 400000 in
/-- **Case 2.2.4 of Property 14 (Double Fan Peel)**: `0 < x`, `z = x - 1`, and `y < w < a_path.length`. -/
theorem prop14_case_224 (T_cur : WTriangulation V) {a_path b_path c_path d_path : List V} {x y w : ℕ}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)
    (hx_pos : 0 < x) (hyw : y < w) (hw : w < a_path.length)
    (hadj : T_cur.G.Adj (d_path[x - 1]'(by have := pre.hx; omega)) (a_path[w]'hw))
    (hno_dx : ∀ (w' : ℕ) (hw' : w' < a_path.length), y < w' →
      ¬ T_cur.G.Adj (d_path[x]'pre.hx) (a_path[w']'hw'))
    (hmin_w : ∀ (w' : ℕ) (hw' : w' < a_path.length), y ≤ w' → w' < w →
      ¬ T_cur.G.Adj (d_path[x - 1]'(by have := pre.hx; omega)) (a_path[w']'hw'))
    (ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
      (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < T_cur.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B)
    (ih14 : ∀ (T_sub : WTriangulation V) (a' b' c' d' : List V) (x' y' : ℕ)
      (pre' : Prop14Preconds T_sub a' b' c' d' x' y'), T_sub.numEdges < T_cur.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property14Inv T_sub a' b' c' d' x' y' pre' A B) :
    ∃ A B : SimpleGraph (StellVert V),
      Property14Inv T_cur a_path b_path c_path d_path x y pre A B := by
  classical
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len; have hd := pre.hd_pos
  have hx := pre.hx; have hy1 := pre.hy1; have hy := pre.hy; have ho := pre.outer_len
  let dx := d_path[x]'hx
  let dz := d_path[x - 1]'(by omega)
  let ay := a_path[y]'hy
  let aw := a_path[w]'hw
  let iu := pre.idxD x le_rfl hx
  let iv := pre.idxA w (by omega) hw
  have hiu_get : T_cur.outerCycle.get iu = dx := pre.get_idxD x le_rfl hx
  have hiv_get : T_cur.outerCycle.get iv = aw := pre.get_idxA w (by omega) hw
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at this; omega
  have hdx_ne_aw : dx ≠ aw := fun h => hne ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
    (hiu_get.trans (h.trans hiv_get.symm)))
  have hdz_dx : T_cur.G.Adj dz dx := by
    have := pre.hd_adj (x - 1) (by omega); simp_rw [show x - 1 + 1 = x by omega] at this; exact this
  have hdz_ne_dx : dz ≠ dx := T_cur.G.ne_of_adj hdz_dx
  have hdz_ne_aw : dz ≠ aw := T_cur.G.ne_of_adj hadj
  have hdz_not_out : dz ∉ T_cur.outerCycle := (pre.hd_int (x - 1) (by omega)).2
  let P : List V := [dx, dz, aw]
  have hP_nodup : P.Nodup := by simp [P, hdz_ne_dx.symm, hdx_ne_aw, hdz_ne_aw]
  have hP_adj : ∀ (k : ℕ) (hk : k + 1 < P.length), T_cur.G.Adj (P[k]'(by omega)) (P[k + 1]'hk) := by
    intro k hk; have hk_cases : k = 0 ∨ k = 1 := by simp [P] at hk; omega
    rcases hk_cases with rfl | rfl; exact hdz_dx.symm; exact hadj
  obtain ⟨W_top, W2, hW1_outer, hW2_outer, hW1_le, hW2_le, hsup, hinf, hverts_union, hverts_inter,
    hfaces_disj, hfaces_union, hW1_lt, hW2_lt⟩ :=
    T_cur.splitAlongPath iu iv hne P (by simp [P]) hP_nodup hiu_get.symm hiv_get.symm hP_adj
      (fun k hk hk0 hk1 => by have hk_eq : k = 1 := by simp [P] at hk hk1; omega
                              subst hk_eq; exact hdz_not_out)
      (fun h => by simp [P] at h)
  have hPint_eq : pathInterior P = [dz] := rfl
  simp only [hPint_eq, List.reverse_singleton] at hW1_outer hW2_outer
  obtain ⟨T_sub, hT_V, hT_G, hT_F, hT_num, hT_len, hT_get⟩ :=
    exists_rotateOuter22 W2 ((a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1))
  have pre' : Prop14Preconds T_sub a_path b_path c_path d_path (x - 1) w :=
    case22_preconds_prev_x T_cur W_top W2 T_sub pre hx_pos (by omega) hw hW1_outer hW2_outer
      hW2_le hsup hverts_inter hfaces_union hT_V hT_G hT_F hT_len hT_get
  obtain ⟨A', B', h'⟩ := ih14 T_sub a_path b_path c_path d_path (x - 1) w pre' (hT_num.symm ▸ hW2_lt)
  have hd_uv : outerDist iu iv = 1 + (w - y) := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
    have h1 : 1 + (d_path.length - x) + (w - y) + T_cur.outerCycle.length - (d_path.length - x) =
        (1 + (w - y)) + T_cur.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_len : W_top.outerCycle.length = w - y + 3 := by
    rw [hW1_outer, List.length_append, T_cur.outerArc_length, hd_uv]; simp; omega
  have hWtop_get_dx : W_top.outerCycle[0]'(by omega) = dx := by
    simp_rw [hW1_outer]; rw [List.getElem_append_left (by rw [T_cur.outerArc_length, hd_uv]; omega),
      T_cur.outerArc_getElem, List.get_eq_getElem]
    have hmod : (iu.val + 0) % T_cur.outerCycle.length = iu.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt iu.isLt]
    simp_rw [hmod]; exact hiu_get
  have hWtop_get_a : ∀ (k : ℕ) (hk : k ≤ w - y),
      W_top.outerCycle[1 + k]'(by omega) = a_path[y + k]'(by omega) := fun k hk => by
    simp_rw [hW1_outer]; rw [List.getElem_append_left (by rw [T_cur.outerArc_length, hd_uv]; omega),
      T_cur.outerArc_getElem, List.get_eq_getElem]
    have hmod : (iu.val + (1 + k)) % T_cur.outerCycle.length = (pre.idxA (y + k) (by omega) (by omega)).val := by
      simp only [iu, Prop14Preconds.idxD, Prop14Preconds.idxA]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp_rw [hmod]
    have ha1 := pre.get_idxA (y + k) (by omega) (by omega)
    simp only [List.get_eq_getElem] at ha1; exact ha1
  let iv_dz : Fin W_top.outerCycle.length := ⟨w - y + 2, by omega⟩
  have hdz_get : W_top.outerCycle.get iv_dz = dz := by
    simp only [iv_dz, List.get_eq_getElem]; simp_rw [hW1_outer]
    rw [List.getElem_append_right (by rw [T_cur.outerArc_length, hd_uv]; omega)]
    simp_rw [show w - y + 2 - (T_cur.outerArc iu iv).length = 0 by rw [T_cur.outerArc_length, hd_uv]; omega]
    simp [dz]
  have hnext_dz : cycNext W_top.houter_len iv_dz = ⟨0, by omega⟩ := by
    apply Fin.ext; simp only [cycNext, iv_dz, hWtop_len]; exact Nat.mod_self _
  have hprev_dz : cycPrev W_top.houter_len iv_dz = ⟨w - y + 1, by omega⟩ := by
    apply Fin.ext; simp only [cycPrev, iv_dz, hWtop_len]
    have h1 : w - y + 2 + (w - y + 3) - 1 = (w - y + 1) + (w - y + 3) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hno_chord_dz : ∀ k : Fin W_top.outerCycle.length,
      W_top.G.Adj (W_top.outerCycle.get iv_dz) (W_top.outerCycle.get k) →
      k = cycPrev W_top.houter_len iv_dz ∨ k = cycNext W_top.houter_len iv_dz := by
    intro k hadj_k; rw [hdz_get] at hadj_k
    by_cases hk0 : k.val = 0
    · right; rw [hnext_dz]; exact Fin.ext hk0
    · by_cases hkl : k.val = w - y + 1
      · left; rw [hprev_dz]; exact Fin.ext hkl
      · by_cases hkdz : k.val = w - y + 2
        · exfalso; have : k = iv_dz := Fin.ext hkdz
          rw [this, hdz_get] at hadj_k; exact W_top.G.loopless.irrefl dz hadj_k
        · exfalso
          have hk_lt : k.val < w - y + 1 := by have := k.isLt; omega
          have hgk : W_top.outerCycle.get k = a_path[y + (k.val - 1)]'(by omega) := by
            have := hWtop_get_a (k.val - 1) (by omega)
            simp_rw [show 1 + (k.val - 1) = k.val by omega] at this; exact this
          rw [hgk] at hadj_k
          exact hmin_w (y + (k.val - 1)) (by omega) (by omega) (by omega) (hW1_le hadj_k)
  -- **PEEL #1**: peel `dz` from `W_top`!
  obtain ⟨e_nodes, he_len, he_nodup, he_start, he_end, _, he_spoke, he_rim, he_chordless,
    he_all_nbrs, fanFaces_e, hfanE_mem, W_mid, hWmid_outer_raw, hWmid_verts, hWmid_G,
    hWmid_disj, hWmid_union, hWmid_lt⟩ :=
    W_top.peelOuterVertexFan (by omega) iv_dz hno_chord_dz
  rw [hdz_get] at he_spoke he_all_nbrs hfanE_mem hWmid_verts hWmid_G
  have he_start' : e_nodes[0]'(by omega) = aw := by
    rw [he_start, hprev_dz]
    have := hWtop_get_a (w - y) le_rfl
    simp_rw [show 1 + (w - y) = w - y + 1 by omega, show y + (w - y) = w by omega] at this; exact this
  have he_end' : e_nodes[e_nodes.length - 1]'(by omega) = dx := by
    rw [he_end, hnext_dz]; exact hWtop_get_dx
  have he_len3 : 3 ≤ e_nodes.length := by
    by_contra hlt; push Not at hlt
    have he2 : e_nodes.length = 2 := by omega
    have hrim0 := he_rim 0 (by omega)
    have h1 : e_nodes[1]'(by omega) = dx := by
      have := he_end'; simp_rw [show e_nodes.length - 1 = 1 by omega] at this; exact this
    rw [he_start', h1] at hrim0
    exact hno_dx w hw hyw ((T_cur.G.adj_comm _ _).mp (hW1_le hrim0))
  -- Normalize `W_mid.outerCycle = [dx] ++ (a_path.drop y).take (w - y + 1) ++ pathInterior e_nodes`
  have hWmid_outer : W_mid.outerCycle = [dx] ++ (a_path.drop y).take (w - y + 1) ++ pathInterior e_nodes := by
    rw [hWmid_outer_raw]; congr 1
    have hd_arc : outerDist (cycNext W_top.houter_len iv_dz) (cycPrev W_top.houter_len iv_dz) = w - y + 1 := by
      rw [hnext_dz, hprev_dz]; unfold outerDist; dsimp
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    apply List.ext_getElem
    · rw [W_top.outerArc_length, hd_arc, List.length_append, List.length_singleton, List.length_take, List.length_drop]; omega
    · intro k hk1 hk2
      rw [W_top.outerArc_getElem, List.get_eq_getElem]
      have hk_le : k ≤ w - y + 1 := by rw [W_top.outerArc_length, hd_arc] at hk1; omega
      have hmod : ((cycNext W_top.houter_len iv_dz).val + k) % W_top.outerCycle.length = k := by
        rw [hnext_dz]; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      simp_rw [hmod]
      cases k with
      | zero => simp [hWtop_get_dx]
      | succ k1 =>
        simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
        have := hWtop_get_a k1 (by omega)
        simp_rw [show 1 + k1 = k1 + 1 by omega] at this; exact this
  have hWmid_len : W_mid.outerCycle.length = 1 + (w - y + 1) + (e_nodes.length - 2) := by
    rw [hWmid_outer, List.length_append, List.length_append, List.length_singleton,
      List.length_take, List.length_drop, pathInterior_length (by omega)]; omega
  -- **PEEL #2**: peel `dx` from `W_mid`!
  let iv_dx : Fin W_mid.outerCycle.length := ⟨0, by omega⟩
  have hdx_get_mid : W_mid.outerCycle.get iv_dx = dx := by
    simp only [iv_dx, List.get_eq_getElem]; simp_rw [hWmid_outer]; simp
  have hnext_dx : cycNext W_mid.houter_len iv_dx = ⟨1, by omega⟩ := by
    apply Fin.ext; simp only [cycNext, iv_dx, hWmid_len]; exact Nat.mod_eq_of_lt (by omega)
  have hprev_dx : cycPrev W_mid.houter_len iv_dx = ⟨(w - y + 1) + (e_nodes.length - 2), by omega⟩ := by
    apply Fin.ext; simp only [cycPrev, iv_dx, hWmid_len, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hno_chord_dx : ∀ k : Fin W_mid.outerCycle.length,
      W_mid.G.Adj (W_mid.outerCycle.get iv_dx) (W_mid.outerCycle.get k) →
      k = cycPrev W_mid.houter_len iv_dx ∨ k = cycNext W_mid.houter_len iv_dx := by
    intro k hadj_k; rw [hdx_get_mid] at hadj_k
    by_cases hk0 : k.val = 0
    · exfalso; have : k = iv_dx := Fin.ext hk0
      rw [this, hdx_get_mid] at hadj_k; exact W_mid.G.loopless.irrefl dx hadj_k
    · by_cases hk1 : k.val = 1
      · right; rw [hnext_dx]; exact Fin.ext hk1
      · by_cases hkl : k.val = (w - y + 1) + (e_nodes.length - 2)
        · left; rw [hprev_dx]; exact Fin.ext hkl
        · exfalso
          have hk_lt : k.val < (w - y + 1) + (e_nodes.length - 2) := by have := k.isLt; omega
          have hgk : W_mid.outerCycle.get k = W_mid.outerCycle[k.val]'k.isLt := rfl
          rw [hgk] at hadj_k
          simp_rw [hWmid_outer] at hadj_k
          by_cases hka : k.val < 1 + (w - y + 1)
          · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]; omega)] at hadj_k
            cases hk_val : k.val with
            | zero => omega
            | succ k1 =>
              simp_rw [hk_val, List.singleton_append, List.getElem_cons_succ, List.getElem_take, List.getElem_drop] at hadj_k
              exact hno_dx (y + k1) (by omega) (by omega) (hW1_le (hWmid_G ▸ hadj_k).1)
          · rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]; omega),
                pathInterior_getElem (by omega)] at hadj_k
            have hW_e : W_top.G.Adj (e_nodes[k.val - ([dx] ++ (a_path.drop y).take (w - y + 1)).length + 1]'(by simp; omega))
                (e_nodes[e_nodes.length - 1]'(by omega)) := by
              rw [he_end']; exact (hWmid_G ▸ hadj_k).1.symm
            exact he_chordless _ (e_nodes.length - 1) (by omega) (by simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]; omega) hW_e
  obtain ⟨g_nodes, hg_len, hg_nodup, hg_start, hg_end, _, hg_spoke, hg_rim, hg_chordless,
    hg_all_nbrs, fanFaces_f, hfanF_mem, T1_raw, hT1_raw_outer, hT1_raw_verts, hT1_raw_G,
    hT1_raw_disj, hT1_raw_union, hT1_raw_lt⟩ :=
    W_mid.peelOuterVertexFan (by omega) iv_dx hno_chord_dx
  rw [hdx_get_mid] at hg_spoke hg_all_nbrs hfanF_mem hT1_raw_verts hT1_raw_G
  have hg_start' : g_nodes[0]'(by omega) = e_nodes[e_nodes.length - 2]'(by omega) := by
    rw [hg_start, hprev_dx]; simp only [List.get_eq_getElem]; simp_rw [hWmid_outer]
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]; omega),
        pathInterior_getElem (by omega)]
    congr 1; simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]; omega
  have hg_end' : g_nodes[g_nodes.length - 1]'(by omega) = ay := by
    rw [hg_end, hnext_dx]; simp only [List.get_eq_getElem]; simp_rw [hWmid_outer]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]; omega)]
    simp [ay]
  obtain ⟨T1, hT1_V, hT1_G, hT1_F, hT1_num, hT1_len, hT1_get⟩ :=
    exists_rotateOuter22 T1_raw (T1_raw.outerCycle.length - (g_nodes.length - 1))
  let a1' := g_nodes
  let b1' := (a_path.drop y).take (w - y + 1)
  let c1' := e_nodes.dropLast
  have tb1 : IsThreeBoundary T1 a1' b1' c1' :=
    case224_tb1 T_cur W_top W_mid T1_raw T1 pre hx_pos hyw hw e_nodes g_nodes he_len3 hg_len
      he_start' hg_start' hg_end' he_chordless hg_chordless hW1_outer hW1_le hWmid_outer hWmid_G
      hT1_raw_outer hT1_raw_G hT1_G hT1_len hT1_get
  obtain ⟨A1, B1, h1⟩ := ih13 T1 a1' b1' c1' tb1
    (by rw [hT1_num]; exact lt_trans hT1_raw_lt (lt_trans hWmid_lt hW1_lt))
  have hext' : ExtendableStellation W2.G W2.verts W2.innerFaces A' B' := by
    rw [← hT_G, ← hT_V, ← hT_F]; exact h'.hext
  have hext1 : ExtendableStellation T1_raw.G T1_raw.verts T1_raw.innerFaces A1 B1 := by
    rw [← hT1_G, ← hT1_V, ← hT1_F]; exact h1.hext
  -- Build `e`-fan `(FA_e, FB_e)` on `(dz, e_nodes, ef)` and `f`-fan `(FA_f, FB_f)` on `(dx, f_nodes := g_nodes.reverse, ff)`!
  let t := e_nodes.length - 1
  have ht2 : 2 ≤ t := by omega
  have hdz_not_e : dz ∉ e_nodes := fun h => W_top.G.loopless.irrefl dz ((he_all_nbrs dz).mpr h)
  let ef : List (Tri V) :=
    (List.range t).pmap (fun k hk =>
      have hk' : k + 1 < e_nodes.length := by rw [List.mem_range] at hk; omega
      mkTri (W_top.G.ne_of_adj (he_rim k hk'))
        (W_top.G.ne_of_adj (he_spoke k (by omega))).symm
        (W_top.G.ne_of_adj (he_spoke (k + 1) hk')).symm)
      (fun _ h => h)
  have hef_len : ef.length = t := by simp [ef]
  have hef_tri : ∀ (k : ℕ) (hk : k < ef.length) (hk1 : k + 1 < e_nodes.length),
      (ef[k]'hk).1 = {e_nodes[k]'(by omega), e_nodes[k + 1]'hk1, dz} := fun k hk hk1 => by
    simp [ef, mkTri]
  have hef_nodup : ef.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨k1, hk1⟩ ⟨k2, hk2⟩ hEq
    have hset : ({e_nodes[k1]'(by omega), e_nodes[k1 + 1]'(by omega), dz} : Finset V) =
        {e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), dz} := by
      rw [← hef_tri k1 hk1 (by omega), ← hef_tri k2 hk2 (by omega)]; exact congrArg Subtype.val hEq
    have hinj := List.nodup_iff_injective_get.mp he_nodup
    have hmem1 : e_nodes[k1]'(by omega) ∈ ({e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), dz} : Finset V) := hset ▸ by simp
    have hmem2 : e_nodes[k1 + 1]'(by omega) ∈ ({e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), dz} : Finset V) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hne1 : e_nodes[k1]'(by omega) ≠ dz := fun h => hdz_not_e (h ▸ List.getElem_mem _)
    have hne2 : e_nodes[k1 + 1]'(by omega) ≠ dz := fun h => hdz_not_e (h ▸ List.getElem_mem _)
    apply Fin.ext; dsimp
    rcases hmem1 with h1a | h1b | h1c
    · have := congrArg Fin.val (hinj (h1a : e_nodes.get ⟨k1, by omega⟩ = e_nodes.get ⟨k2, by omega⟩)); dsimp at this; exact this
    · rcases hmem2 with h2a | h2b | h2c
      · have c1 := congrArg Fin.val (hinj (h1b : e_nodes.get ⟨k1, by omega⟩ = e_nodes.get ⟨k2 + 1, by omega⟩))
        have c2 := congrArg Fin.val (hinj (h2a : e_nodes.get ⟨k1 + 1, by omega⟩ = e_nodes.get ⟨k2, by omega⟩))
        dsimp at c1 c2; omega
      · have c1 := congrArg Fin.val (hinj (h1b : e_nodes.get ⟨k1, by omega⟩ = e_nodes.get ⟨k2 + 1, by omega⟩))
        have c2 := congrArg Fin.val (hinj (h2b : e_nodes.get ⟨k1 + 1, by omega⟩ = e_nodes.get ⟨k2 + 1, by omega⟩))
        dsimp at c1 c2; omega
      · exact (hne2 h2c).elim
    · exact (hne1 h1c).elim
  have hef_toFinset : ef.toFinset = fanFaces_e := by
    ext tr; rw [List.mem_toFinset, hfanE_mem]
    constructor
    · intro hmem; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨k, by omega, ?_⟩
      rw [hef_tri k hk (by omega)]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    · rintro ⟨k, hk, htr⟩
      refine List.mem_iff_getElem.mpr ⟨k, by omega, Subtype.ext ?_⟩
      rw [hef_tri k (by omega) hk, htr]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  let f_nodes : List V := g_nodes.reverse
  have hf_len : f_nodes.length = g_nodes.length := List.length_reverse
  have hf_nodup : f_nodes.Nodup := List.nodup_reverse.mpr hg_nodup
  have hdx_not_f : dx ∉ f_nodes := fun h => W_mid.G.loopless.irrefl dx ((hg_all_nbrs dx).mpr (List.mem_reverse.mp h))
  have hf_spoke : ∀ (k : ℕ) (hk : k < f_nodes.length), W_mid.G.Adj dx (f_nodes[k]'hk) := fun k hk => by
    simp only [f_nodes, List.getElem_reverse]; exact hg_spoke _ (by omega)
  have hf_rim : ∀ (k : ℕ) (hk : k + 1 < f_nodes.length),
      W_mid.G.Adj (f_nodes[k]'(by omega)) (f_nodes[k + 1]'hk) := fun k hk => by
    simp only [f_nodes, List.getElem_reverse]
    have h0 := hg_rim (g_nodes.length - 1 - (k + 1)) (by omega)
    simp_rw [show g_nodes.length - 1 - (k + 1) + 1 = g_nodes.length - 1 - k by omega] at h0
    exact h0.symm
  have hf_start' : f_nodes[0]'(by omega) = ay := by
    simp only [f_nodes, List.getElem_reverse, Nat.sub_zero]; exact hg_end'
  have hf_end' : f_nodes[f_nodes.length - 1]'(by omega) = e_nodes[e_nodes.length - 2]'(by omega) := by
    simp only [f_nodes, List.length_reverse, List.getElem_reverse]
    simp_rw [show g_nodes.length - 1 - (g_nodes.length - 1) = 0 by omega]; exact hg_start'
  let u := f_nodes.length - 1
  have hu1 : 1 ≤ u := by omega
  let ff : List (Tri V) :=
    (List.range u).pmap (fun k hk =>
      have hk' : k + 1 < f_nodes.length := by rw [List.mem_range] at hk; omega
      mkTri (W_mid.G.ne_of_adj (hf_rim k hk'))
        (W_mid.G.ne_of_adj (hf_spoke k (by omega))).symm
        (W_mid.G.ne_of_adj (hf_spoke (k + 1) hk')).symm)
      (fun _ h => h)
  have hff_len : ff.length = u := by simp [ff]
  have hff_tri : ∀ (k : ℕ) (hk : k < ff.length) (hk1 : k + 1 < f_nodes.length),
      (ff[k]'hk).1 = {f_nodes[k]'(by omega), f_nodes[k + 1]'hk1, dx} := fun k hk hk1 => by
    simp [ff, mkTri]
  have hff_nodup : ff.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨k1, hk1⟩ ⟨k2, hk2⟩ hEq
    have hset : ({f_nodes[k1]'(by omega), f_nodes[k1 + 1]'(by omega), dx} : Finset V) =
        {f_nodes[k2]'(by omega), f_nodes[k2 + 1]'(by omega), dx} := by
      rw [← hff_tri k1 hk1 (by omega), ← hff_tri k2 hk2 (by omega)]; exact congrArg Subtype.val hEq
    have hinj := List.nodup_iff_injective_get.mp hf_nodup
    have hmem1 : f_nodes[k1]'(by omega) ∈ ({f_nodes[k2]'(by omega), f_nodes[k2 + 1]'(by omega), dx} : Finset V) := hset ▸ by simp
    have hmem2 : f_nodes[k1 + 1]'(by omega) ∈ ({f_nodes[k2]'(by omega), f_nodes[k2 + 1]'(by omega), dx} : Finset V) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hne1 : f_nodes[k1]'(by omega) ≠ dx := fun h => hdx_not_f (h ▸ List.getElem_mem _)
    have hne2 : f_nodes[k1 + 1]'(by omega) ≠ dx := fun h => hdx_not_f (h ▸ List.getElem_mem _)
    apply Fin.ext; dsimp
    rcases hmem1 with h1a | h1b | h1c
    · have := congrArg Fin.val (hinj (h1a : f_nodes.get ⟨k1, by omega⟩ = f_nodes.get ⟨k2, by omega⟩)); dsimp at this; exact this
    · rcases hmem2 with h2a | h2b | h2c
      · have c1 := congrArg Fin.val (hinj (h1b : f_nodes.get ⟨k1, by omega⟩ = f_nodes.get ⟨k2 + 1, by omega⟩))
        have c2 := congrArg Fin.val (hinj (h2a : f_nodes.get ⟨k1 + 1, by omega⟩ = f_nodes.get ⟨k2, by omega⟩))
        dsimp at c1 c2; omega
      · have c1 := congrArg Fin.val (hinj (h1b : f_nodes.get ⟨k1, by omega⟩ = f_nodes.get ⟨k2 + 1, by omega⟩))
        have c2 := congrArg Fin.val (hinj (h2b : f_nodes.get ⟨k1 + 1, by omega⟩ = f_nodes.get ⟨k2 + 1, by omega⟩))
        dsimp at c1 c2; omega
      · exact (hne2 h2c).elim
    · exact (hne1 h1c).elim
  have hff_toFinset : ff.toFinset = fanFaces_f := by
    ext tr; rw [List.mem_toFinset, hfanF_mem]
    constructor
    · intro hmem; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨g_nodes.length - 1 - (k + 1), by omega, ?_⟩
      rw [hff_tri k hk (by omega)]
      simp only [f_nodes, List.getElem_reverse]
      simp_rw [show g_nodes.length - 1 - (k + 1) + 1 = g_nodes.length - 1 - k by omega]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    · rintro ⟨k, hk, htr⟩
      refine List.mem_iff_getElem.mpr ⟨g_nodes.length - 1 - (k + 1), by omega, Subtype.ext ?_⟩
      rw [hff_tri (g_nodes.length - 1 - (k + 1)) (by omega) (by omega), htr]
      simp only [f_nodes, List.getElem_reverse]
      simp_rw [show g_nodes.length - 1 - (g_nodes.length - 1 - (k + 1)) = k + 1 by omega,
        show g_nodes.length - 1 - (g_nodes.length - 1 - (k + 1) + 1) = k by omega]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  -- Invoke both reusable fan builders!
  obtain ⟨hext_e, hFAe_cog, hFAe_conn, hFAe_side_e0, hFAe_adj_et, hFAe_rims, hGe_adj⟩ :=
    cappedFan_with_lastSpokeCap_props dz e_nodes ef he_len3 (by omega) he_nodup hef_nodup hdz_not_e hef_tri
  have hFAe_side_last :=
    cappedFan_with_lastSpokeCap_side_lastRim dz e_nodes ef he_len3 (by omega) he_nodup hef_nodup hdz_not_e
  obtain ⟨hext_f, hFAf_cog, hFAf_conn, hFAf_side_f0, hFAf_side_fu, hFAf_rims, hGf_adj⟩ :=
    cappedFan_with_splitLastFace_props dx f_nodes ff (by omega) (by omega) hf_nodup hff_nodup hdx_not_f hff_tri
  let FA_e := cappedRimFan dz e_nodes ef (ef.length - 1) (by omega) (by omega) ⊔
    triangleCap (origVert dz) (origVert (e_nodes[ef.length - 1]'(by omega))) (origVert (e_nodes[ef.length]'(by omega))) ⊔
    triangleCap (origVert dz) (origVert (e_nodes[ef.length]'(by omega))) (fVert (ef[ef.length - 1]'(by omega)))
  let FB_e := pendantStar (origVert dz) ef (ef.length - 1) (by omega) ⊔
    singleEdgeGraph (origVert (e_nodes[ef.length - 1]'(by omega))) (fVert (ef[ef.length - 1]'(by omega)))
  let Ge := cappedRimFanBase dz e_nodes (ef.length - 1) (by omega) ⊔
    singleEdgeGraph dz (e_nodes[ef.length]'(by omega)) ⊔
    singleEdgeGraph (e_nodes[ef.length - 1]'(by omega)) (e_nodes[ef.length]'(by omega))
  let FA_f := cappedRimFan dx f_nodes ff (ff.length - 1) (by omega) (by omega) ⊔
    (singleEdgeGraph (origVert dx) (origVert (f_nodes[ff.length]'(by omega))) ⊔
     triangleCap (origVert dx) (origVert (f_nodes[ff.length]'(by omega))) (fVert (ff[ff.length - 1]'(by omega))))
  let FB_f := pendantStar (origVert dx) ff (ff.length - 1) (by omega) ⊔
    singleEdgeGraph (origVert (f_nodes[ff.length - 1]'(by omega))) (fVert (ff[ff.length - 1]'(by omega))) ⊔
    singleEdgeGraph (origVert (f_nodes[ff.length - 1]'(by omega))) (origVert (f_nodes[ff.length]'(by omega)))
  let Gf := cappedRimFanBase dx f_nodes (ff.length - 1) (by omega) ⊔
    singleEdgeGraph dx (f_nodes[ff.length]'(by omega)) ⊔
    singleEdgeGraph (f_nodes[ff.length - 1]'(by omega)) (f_nodes[ff.length]'(by omega))
  let et1 := e_nodes[ef.length - 1]'(by omega)
  let ft1 := ef[ef.length - 1]'(by omega)
  let fu1 := f_nodes[ff.length - 1]'(by omega)
  let ffu1 := ff[ff.length - 1]'(by omega)
  have he_et_eq : e_nodes[ef.length]'(by omega) = dx := by rw [← he_end']; congr 1
  have hf_fu_eq : f_nodes[ff.length]'(by omega) = et1 := by
    have h0 : f_nodes[ff.length]'(by omega) = f_nodes[f_nodes.length - 1]'(by omega) := by congr 1
    rw [h0, hf_end']; dsimp only [et1]; congr 1; omega
  -- Check `Vfan_f ⊆ W_mid.verts`, `Vfan_e ⊆ W_top.verts`, and `Vfan_e ∩ Vfan_f = {dx, et1}`!
  let Ve : Finset V := insert dz e_nodes.toFinset
  let Vf : Finset V := insert dx f_nodes.toFinset
  have hVe_sub : Ve ⊆ W_top.verts := by
    intro v0 hv0; simp only [Ve, Finset.mem_insert, List.mem_toFinset] at hv0
    rcases hv0 with rfl | hv0
    · exact W_top.outerCycle_subset_verts (by rw [← hdz_get]; exact List.mem_toFinset.mpr (List.get_mem _ _))
    · exact (W_top.hsupp ((he_all_nbrs v0).mpr hv0)).2
  have hVf_sub : Vf ⊆ W_mid.verts := by
    intro v0 hv0; simp only [Vf, Finset.mem_insert, List.mem_toFinset] at hv0
    rcases hv0 with rfl | hv0
    · exact W_mid.outerCycle_subset_verts (by rw [← hdx_get_mid]; exact List.mem_toFinset.mpr (List.get_mem _ _))
    · exact (W_mid.hsupp ((hg_all_nbrs v0).mpr (List.mem_reverse.mp hv0))).2
  have hVmid_union : Vf ∪ T1_raw.verts = W_mid.verts := by
    rw [hT1_raw_verts]; ext v0; simp only [Finset.mem_union, Finset.mem_erase, Vf, Finset.mem_insert]
    exact ⟨by rintro (h | ⟨_, h⟩); exact hVf_sub (by simpa [Vf] using h); exact h,
           fun h => by by_cases h0 : v0 = dx; exact Or.inl (Or.inl h0); exact Or.inr ⟨h0, h⟩⟩
  have hVtop_union : Ve ∪ W_mid.verts = W_top.verts := by
    rw [hWmid_verts]; ext v0; simp only [Finset.mem_union, Finset.mem_erase, Ve, Finset.mem_insert]
    exact ⟨by rintro (h | ⟨_, h⟩); exact hVe_sub (by simpa [Ve] using h); exact h,
           fun h => by by_cases h0 : v0 = dz; exact Or.inl (Or.inl h0); exact Or.inr ⟨h0, h⟩⟩
  have hVe_inter_Vf : Ve ∩ Vf = {dx, et1} := by
    ext v0; simp only [Ve, Vf, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
    constructor
    · rintro ⟨h1 | hve, h2 | hvf⟩
      · exact (hdz_ne_dx (h1.symm.trans h2)).elim
      · subst h1; have := hVf_sub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hvf))
        rw [hWmid_verts] at this; exact ((Finset.mem_erase.mp this).1 rfl).elim
      · subst h2; exact Or.inl rfl
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hve
        by_cases hkt : k = e_nodes.length - 1
        · subst hkt; exact Or.inl he_end'
        · by_cases hkt1 : k = e_nodes.length - 2
          · subst hkt1; right; dsimp only [et1]; congr 1; omega
          · exfalso
            have hadj_dx : W_top.G.Adj (e_nodes[k]'hk) (e_nodes[e_nodes.length - 1]'(by omega)) := by
              rw [he_end']; exact (hWmid_G ▸ ((hg_all_nbrs _).mpr (List.mem_reverse.mp hvf))).1.symm
            exact he_chordless k (e_nodes.length - 1) (by omega) (by omega) hadj_dx
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (he_end' ▸ List.getElem_mem _), Or.inl rfl⟩
      · refine ⟨Or.inr (List.getElem_mem _), Or.inr ?_⟩
        rw [← hf_fu_eq]; exact List.getElem_mem _
  -- Combine `ExtendableStellation` on `W_mid = Gf ⊔ T1_raw`, then `W_top = Ge ⊔ W_mid`, then `T_cur = W2 ⊔ W_top`!
  have hGmid_union : Gf ⊔ T1_raw.G = W_mid.G := by
    ext a b; rw [SimpleGraph.sup_adj, hT1_raw_G]
    change Gf.Adj a b ∨ (deleteVert W_mid.G dx).Adj a b ↔ W_mid.G.Adj a b
    rw [hGf_adj]; simp only [deleteVert]
    constructor
    · rintro ((⟨k, hk, he⟩ | ⟨k, hk, he⟩) | ⟨h, _, _⟩)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hf_spoke k hk; exact (hf_spoke k hk).symm
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hf_rim k hk; exact (hf_rim k hk).symm
      · exact h
    · intro hab
      by_cases ha0 : a = dx
      · subst ha0; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr ((hg_all_nbrs b).mp hab))
        exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
      · by_cases hb0 : b = dx
        · subst hb0; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr ((hg_all_nbrs a).mp hab.symm))
          exact Or.inl (Or.inl ⟨k, hk, Sym2.eq_swap⟩)
        · exact Or.inr ⟨hab, ha0, hb0⟩
  have hGtop_union : Ge ⊔ W_mid.G = W_top.G := by
    ext a b; rw [SimpleGraph.sup_adj, hWmid_G]
    change Ge.Adj a b ∨ (deleteVert W_top.G dz).Adj a b ↔ W_top.G.Adj a b
    rw [hGe_adj]; simp only [deleteVert]
    constructor
    · rintro ((⟨k, hk, he⟩ | ⟨k, hk, he⟩) | ⟨h, _, _⟩)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he_spoke k hk; exact (he_spoke k hk).symm
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he_rim k hk; exact (he_rim k hk).symm
      · exact h
    · intro hab
      by_cases ha0 : a = dz
      · subst ha0; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((he_all_nbrs b).mp hab)
        exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
      · by_cases hb0 : b = dz
        · subst hb0; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((he_all_nbrs a).mp hab.symm)
          exact Or.inl (Or.inl ⟨k, hk, Sym2.eq_swap⟩)
        · exact Or.inr ⟨hab, ha0, hb0⟩
  have hA1_lastRim_f : A1.Adj (origVert fu1) (origVert et1) := by
    have h0 := h1.ha12_side.1
    simp only [a1'] at h0
    have hg0 : g_nodes[0]'(by omega) = et1 := by rw [hg_start']; dsimp only [et1]; congr 1; omega
    have hg1 : g_nodes[1]'(by omega) = fu1 := by
      simp only [fu1, f_nodes, List.getElem_reverse]; congr 1; omega
    rw [hg0, hg1] at h0; exact h0.symm
  have hext_mid : ExtendableStellation W_mid.G W_mid.verts W_mid.innerFaces (FA_f ⊔ B1) (FB_f ⊔ A1) := by
    rw [hff_toFinset] at hext_f
    apply hext_f.of_union hext1.symm hGmid_union hVmid_union hT1_raw_disj.symm
      (by rw [Finset.union_comm, hT1_raw_union])
    intro a b hfan_ab hT1_ab
    rw [hGf_adj] at hfan_ab; rw [hT1_raw_G] at hT1_ab
    rcases hfan_ab with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
    · exfalso; rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT1_ab.2.1 rfl
      · exact hT1_ab.2.2 rfl
    · by_cases hkl : k + 1 < ff.length
      · have hB1_rim : B1.Adj (origVert (f_nodes[k]'(by omega))) (origVert (f_nodes[k + 1]'hk)) := by
          have hbr := h1.ha_bridges (g_nodes.length - 1 - (k + 1)) (by simp [a1']; omega) (by omega)
          simp only [a1'] at hbr
          have h1' : g_nodes[g_nodes.length - 1 - (k + 1)]'(by omega) = f_nodes[k + 1]'hk := by
            simp only [f_nodes, List.getElem_reverse]
          have h2' : g_nodes[g_nodes.length - 1 - (k + 1) + 1]'(by omega) = f_nodes[k]'(by omega) := by
            simp only [f_nodes, List.getElem_reverse]; congr 1; omega
          rw [h1', h2'] at hbr; exact hbr.1.symm
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ => hB1_rim, fun _ => hFAf_rims k hkl⟩
        · exact ⟨fun _ => hB1_rim.symm, fun _ => (hFAf_rims k hkl).symm⟩
      · have hk_eq : k = ff.length - 1 := by omega
        subst hk_eq
        simp_rw [show ff.length - 1 + 1 = ff.length by omega] at he
        have hA1' : A1.Adj (origVert fu1) (origVert (f_nodes[ff.length]'(by omega))) := by rwa [hf_fu_eq]
        have hnot_B1 := hext1.not_adj_right_of_left hA1'
        have hnot_FA := hext_f.not_adj_left_of_right (Or.inr (singleEdgeGraph_self_adj (fun h => by
          have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hf_nodup)
            (Sum.inl.inj h : f_nodes.get ⟨ff.length - 1, by omega⟩ = f_nodes.get ⟨ff.length, by omega⟩))
          dsimp at hfin; omega)))
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h => (hnot_FA h).elim, fun h => (hnot_B1 h).elim⟩
        · exact ⟨fun h => (hnot_FA h.symm).elim, fun h => (hnot_B1 h.symm).elim⟩
  have hext_top : ExtendableStellation W_top.G W_top.verts W_top.innerFaces (FA_e ⊔ (FA_f ⊔ B1)) (FB_e ⊔ (FB_f ⊔ A1)) := by
    rw [hef_toFinset] at hext_e
    apply hext_e.of_union hext_mid hGtop_union hVtop_union hWmid_disj.symm
      (by rw [Finset.union_comm, hWmid_union])
    intro a b hfan_ab hmid_ab
    rw [hGe_adj] at hfan_ab; rw [hWmid_G] at hmid_ab
    rcases hfan_ab with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
    · exfalso; rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmid_ab.2.1 rfl
      · exact hmid_ab.2.2 rfl
    · by_cases hkl : k + 1 < ef.length
      · have hB1_rim : B1.Adj (origVert (e_nodes[k]'(by omega))) (origVert (e_nodes[k + 1]'hk)) := by
          have hbr := h1.hc_bridges k (by simp [c1']; omega)
          simpa only [c1', List.getElem_dropLast] using hbr.1
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ => Or.inr hB1_rim, fun _ => hFAe_rims k hk⟩
        · exact ⟨fun _ => Or.inr hB1_rim.symm, fun _ => (hFAe_rims k hk).symm⟩
      · have hk_eq : k = ef.length - 1 := by omega
        subst hk_eq
        simp_rw [show ef.length - 1 + 1 = ef.length by omega] at he
        have hFAf_dxet1 : FA_f.Adj (origVert et1) (origVert (e_nodes[ef.length]'(by omega))) := by
          rw [he_et_eq, ← hf_fu_eq]; exact hFAf_side_fu.1.symm
        have hFAe_last : FA_e.Adj (origVert et1) (origVert (e_nodes[ef.length]'(by omega))) := by
          have h0 := hFAe_rims (ef.length - 1) hk
          simp_rw [show ef.length - 1 + 1 = ef.length by omega] at h0; exact h0
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ => Or.inl hFAf_dxet1, fun _ => hFAe_last⟩
        · exact ⟨fun _ => Or.inl hFAf_dxet1.symm, fun _ => hFAe_last.symm⟩
  have hFAe_adj_dxdz : FA_e.Adj (origVert dx) (origVert dz) := by
    have h0 : FA_e.Adj (origVert (e_nodes[ef.length]'(by omega))) (origVert dz) := hFAe_adj_et.symm
    rwa [he_et_eq] at h0
  have hext : ExtendableStellation T_cur.G T_cur.verts T_cur.innerFaces
      ((A' ⊔ (FA_e ⊔ FA_f)) ⊔ B1) ((B' ⊔ FB_e ⊔ FB_f) ⊔ A1) := by
    have hcomb := hext'.of_union hext_top (by rw [sup_comm, hsup])
      (by rw [Finset.union_comm, hverts_union]) hfaces_disj.symm
      (by rw [Finset.union_comm, hfaces_union]) (by
        intro a b h2ab h1ab
        have hinf' : (pathGraph P).Adj a b := hinf ▸ ⟨h1ab, h2ab⟩
        rw [pathGraph_adj_iff hP_nodup] at hinf'
        rcases hinf' with ⟨k, hk, heq⟩
        have hk_cases : k = 0 ∨ k = 1 := by simp [P] at hk; omega
        have hA'_dxdz : A'.Adj (origVert dx) (origVert dz) := by
          have hbr := h'.hd_bridges (x - 1) (by omega) le_rfl
          simp_rw [show x - 1 + 1 = x by omega] at hbr; exact hbr.1.symm
        have hA'_dzaw : A'.Adj (origVert dz) (origVert aw) := h'.hdx_ay_side.1
        have hFAe_dzaw : FA_e.Adj (origVert dz) (origVert aw) := he_start' ▸ hFAe_side_e0.1
        rcases hk_cases with rfl | rfl
        · simp only [P] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun _ => Or.inl hFAe_adj_dxdz, fun _ => hA'_dxdz⟩
          · exact ⟨fun _ => Or.inl hFAe_adj_dxdz.symm, fun _ => hA'_dxdz.symm⟩
        · simp only [P] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun _ => Or.inl hFAe_dzaw, fun _ => hA'_dzaw⟩
          · exact ⟨fun _ => Or.inl hFAe_dzaw.symm, fun _ => hA'_dzaw.symm⟩)
    have hA_eq : A' ⊔ (FA_e ⊔ (FA_f ⊔ B1)) = (A' ⊔ (FA_e ⊔ FA_f)) ⊔ B1 := by ac_rfl
    have hB_eq : B' ⊔ (FB_e ⊔ (FB_f ⊔ A1)) = (B' ⊔ FB_e ⊔ FB_f) ⊔ A1 := by ac_rfl
    rw [hA_eq, hB_eq] at hcomb; exact hcomb
  -- Glue `FA_ef := FA_e ⊔ FA_f` via `twoSum_side` along `(origVert dx, origVert et1)`!
  let S' : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  let Se : Set (StellVert V) := (stellVerts Ve fanFaces_e : Set (StellVert V))
  let Sf : Set (StellVert V) := (stellVerts Vf fanFaces_f : Set (StellVert V))
  let S1_raw : Set (StellVert V) := (stellVerts T1_raw.verts T1_raw.innerFaces : Set (StellVert V))
  have hFAe_supp : SupportedOn FA_e Se := by dsimp only [Se]; rw [← hef_toFinset]; exact hext_e.hsuppA
  have hFAf_supp : SupportedOn FA_f Sf := by dsimp only [Sf]; rw [← hff_toFinset]; exact hext_f.hsuppA
  have hFAe_conn' : ConnectedOn FA_e Se := by dsimp only [Se]; rw [← hef_toFinset]; exact hFAe_conn
  have hFAf_conn' : ConnectedOn FA_f Sf := by dsimp only [Sf]; rw [← hff_toFinset]; exact hFAf_conn
  have hdisj_ef : Disjoint fanFaces_e fanFaces_f :=
    Finset.disjoint_of_subset_right (by rw [← hT1_raw_union]; exact Finset.subset_union_right) hWmid_disj.symm
  have hSe_inter_Sf : Se ∩ Sf = {origVert dx, origVert et1} := by
    rw [← Finset.coe_inter, stellVerts_inter_of_disj_faces hdisj_ef, hVe_inter_Vf]
    ext z; cases z <;> simp
  have hFAe_side_dxet1 : IsSide FA_e (origVert dx) (origVert et1) := by
    have h0 : IsSide FA_e (origVert et1) (origVert (e_nodes[ef.length]'(by omega))) := hFAe_side_last
    rw [he_et_eq] at h0; exact h0.symm
  have hFAf_side_dxet1 : IsSide FA_f (origVert dx) (origVert et1) := by
    have h0 : IsSide FA_f (origVert dx) (origVert (f_nodes[ff.length]'(by omega))) := hFAf_side_fu
    rwa [hf_fu_eq] at h0
  have hFAef_cog : IsCOG (FA_e ⊔ FA_f) :=
    hFAe_cog.twoSum_side hFAf_cog hFAe_supp hFAf_supp hSe_inter_Sf.subset hFAe_side_dxet1 hFAf_side_dxet1
  have hFAef_supp : SupportedOn (FA_e ⊔ FA_f) (Se ∪ Sf) := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (hFAe_supp h).1, Or.inl (hFAe_supp h).2⟩
    · exact ⟨Or.inr (hFAf_supp h).1, Or.inr (hFAf_supp h).2⟩
  have hFAef_conn : ConnectedOn (FA_e ⊔ FA_f) (Se ∪ Sf) :=
    ConnectedOn.of_sup_overlap hFAe_conn' hFAf_conn'
      (hSe_inter_Sf.symm ▸ Set.mem_insert _ _).1 (hSe_inter_Sf.symm ▸ Set.mem_insert _ _).2
  have hFAef_side_dzaw : IsSide (FA_e ⊔ FA_f) (origVert dz) (origVert aw) := by
    have h0 : IsSide FA_e (origVert dz) (origVert aw) := he_start' ▸ hFAe_side_e0
    apply h0.twoSum_side_left_of_ne hFAe_supp hFAf_supp hSe_inter_Sf hFAe_side_dxet1.1
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hdz_ne_dx (Sum.inl.inj h)
    · exact hdz_not_e (Sum.inl.inj h ▸ List.getElem_mem _)
  have hay_ne_et1 : ay ≠ et1 := by
    rw [← hf_start', ← hf_fu_eq]
    intro h
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hf_nodup)
      (h : f_nodes.get ⟨0, by omega⟩ = f_nodes.get ⟨ff.length, by omega⟩))
    dsimp at hfin; omega
  have hFAef_side_dxay : IsSide (FA_e ⊔ FA_f) (origVert dx) (origVert ay) := by
    have h0 : IsSide FA_f (origVert dx) (origVert ay) := hf_start' ▸ hFAf_side_f0
    apply h0.twoSum_side_right_of_ne hFAe_supp hFAf_supp hSe_inter_Sf hFAf_side_dxet1.1
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hay_ne_et1 (Sum.inl.inj h)
    · exact hdx_not_f (by rw [Sum.inl.inj h, ← hf_fu_eq]; exact List.getElem_mem _)
  -- Glue `A' ⊔ (FA_e ⊔ FA_f)` via `glue_bridge_side_fan` at `{dx, dz, aw}`!
  have hP_inter : W_top.verts ∩ W2.verts = P.toFinset := hverts_inter
  have hS'_inter_Sef : S' ∩ (Se ∪ Sf) = {origVert dx, origVert dz, origVert aw} := by
    have hSef_eq : Se ∪ Sf = (stellVerts (Ve ∪ Vf) (fanFaces_e ∪ fanFaces_f) : Set (StellVert V)) := by
      rw [← Finset.coe_union, stellVerts_union]
    have hdisj_2ef : Disjoint W2.innerFaces (fanFaces_e ∪ fanFaces_f) := by
      rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_of_subset_right (by rw [← hWmid_union]; exact Finset.subset_union_right) hfaces_disj.symm,
        Finset.disjoint_of_subset_right
          (by rw [← hWmid_union, ← hT1_raw_union]; exact Finset.subset_union_left.trans' Finset.subset_union_right)
          hfaces_disj.symm⟩
    rw [hSef_eq, ← Finset.coe_inter, stellVerts_inter_of_disj_faces hdisj_2ef]
    have hV_inter : W2.verts ∩ (Ve ∪ Vf) = {dx, dz, aw} := by
      ext v0; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv2, hve | hvf⟩
        · have hP : v0 ∈ P.toFinset := hP_inter ▸ Finset.mem_inter.mpr ⟨hVe_sub hve, hv2⟩
          simpa [P] using hP
        · have htop : v0 ∈ W_top.verts := by rw [← hVtop_union]; exact Finset.mem_union_right _ (hVf_sub hvf)
          have hP : v0 ∈ P.toFinset := hP_inter ▸ Finset.mem_inter.mpr ⟨htop, hv2⟩
          simpa [P] using hP
      · rintro (rfl | rfl | rfl)
        · exact ⟨(Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : dx ∈ P.toFinset))).2,
            Or.inl (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (he_end' ▸ List.getElem_mem _)))⟩
        · exact ⟨(Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : dz ∈ P.toFinset))).2,
            Or.inl (Finset.mem_insert_self _ _)⟩
        · exact ⟨(Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : aw ∈ P.toFinset))).2,
            Or.inl (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (he_start' ▸ List.getElem_mem _)))⟩
    rw [hV_inter]; ext z; cases z <;> simp
  have hA'_dxdz_br : IsCOGBridge A' (origVert dx) (origVert dz) := by
    have hbr := h'.hd_bridges (x - 1) (by omega) le_rfl
    simp_rw [show x - 1 + 1 = x by omega] at hbr; exact hbr.symm
  have hA_mid := h'.hA_cog.glue_bridge_side_fan hFAef_cog hext'.hsuppA hFAef_supp
    (by have h0 := h'.hA_conn; rw [hT_V, hT_F] at h0; exact h0) hFAef_conn hS'_inter_Sef
    hA'_dxdz_br h'.hdx_ay_side (Or.inl hFAe_adj_dxdz) hFAef_side_dzaw
    (fun h => hdx_ne_aw (Sum.inl.inj h).symm)
  have hA_mid_supp : SupportedOn (A' ⊔ (FA_e ⊔ FA_f)) (S' ∪ (Se ∪ Sf)) := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (hext'.hsuppA h).1, Or.inl (hext'.hsuppA h).2⟩
    · exact ⟨Or.inr (hFAef_supp h).1, Or.inr (hFAef_supp h).2⟩
  -- Glue `(A' ⊔ (FA_e ⊔ FA_f)) ⊔ B1` via `glue_twoComp_bridgePaths`!
  have hB1_2c : HasTwoCompsSep B1 S1_raw (origVert ay) (origVert aw) := by
    have h0 := h1.hB_2comp; rw [hT1_V, hT1_F] at h0
    have hb0 : b1'[0]'(by simp [b1']; omega) = ay := by simp [b1', ay]
    have hbl : b1'[b1'.length - 1]'(by simp [b1']; omega) = aw := by
      simp only [b1', List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]; congr 1; omega
    rwa [hb0, hbl] at h0
  let Pu : List (StellVert V) := f_nodes.dropLast.map origVert
  let Pv : List (StellVert V) := e_nodes.dropLast.map origVert
  have hSmid_inter_S1 : (S' ∪ (Se ∪ Sf)) ∩ S1_raw =
      (Pu.toFinset : Set (StellVert V)) ∪ (Pv.toFinset : Set (StellVert V)) := by
    have hSmid_eq : S' ∪ (Se ∪ Sf) =
        (stellVerts (W2.verts ∪ (Ve ∪ Vf)) (W2.innerFaces ∪ (fanFaces_e ∪ fanFaces_f)) : Set (StellVert V)) := by
      rw [← Finset.coe_union, stellVerts_union, ← Finset.coe_union, stellVerts_union]
    have hdisj_f : Disjoint (W2.innerFaces ∪ (fanFaces_e ∪ fanFaces_f)) T1_raw.innerFaces := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right
          (by rw [← hWmid_union, ← hT1_raw_union]; exact Finset.subset_union_left.trans Finset.subset_union_left)
          hfaces_disj.symm,
        Finset.disjoint_of_subset_right (by rw [← hT1_raw_union]; exact Finset.subset_union_left) hWmid_disj.symm,
        hT1_raw_disj.symm⟩
    rw [hSmid_eq, ← Finset.coe_inter, stellVerts_inter_of_disj_faces hdisj_f]
    ext z; cases z with
    | inr f => simp only [Pu, Pv, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, Set.mem_union, List.mem_toFinset, List.mem_map, or_self]
    | inl v0 =>
      simp only [Pu, Pv, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, exists_eq_right, Set.mem_union, List.mem_toFinset, List.mem_map,
        Finset.mem_inter, Finset.mem_union, hT1_raw_verts, hWmid_verts, Finset.mem_erase,
        Ve, Vf, Finset.mem_insert]
      constructor
      · rintro ⟨hv2 | (rfl | hve) | (rfl | hvf), hv_ne_dx, hv_ne_dz, hv_top⟩
        · have hP : v0 ∈ P.toFinset := hP_inter ▸ Finset.mem_inter.mpr ⟨hv_top, hv2⟩
          simp only [P, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl
          · exact (hv_ne_dx rfl).elim
          · exact (hv_ne_dz rfl).elim
          · right; refine List.mem_iff_getElem.mpr ⟨0, by simp; omega, ?_⟩
            simp only [List.getElem_dropLast]; exact he_start'
        · exact (hv_ne_dz rfl).elim
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hve
          by_cases hkl : k = e_nodes.length - 1
          · subst hkl; exact (hv_ne_dx he_end').elim
          · right; refine List.mem_iff_getElem.mpr ⟨k, by simp; omega, ?_⟩; simp only [List.getElem_dropLast]
        · exact (hv_ne_dx rfl).elim
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvf
          by_cases hkl : k = f_nodes.length - 1
          · subst hkl
            right; refine List.mem_iff_getElem.mpr ⟨e_nodes.length - 2, by simp; omega, ?_⟩
            simp only [List.getElem_dropLast]; exact hf_end'.symm
          · left; refine List.mem_iff_getElem.mpr ⟨k, by simp; omega, ?_⟩; simp only [List.getElem_dropLast]
      · rintro (hvf | hve)
        · have hvf' : v0 ∈ f_nodes := List.dropLast_subset _ hvf
          have hmid := hVf_sub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hvf'))
          rw [hWmid_verts] at hmid
          exact ⟨Or.inr (Or.inr (Or.inr hvf')), fun h => hdx_not_f (h ▸ hvf'),
            (Finset.mem_erase.mp hmid).1, (Finset.mem_erase.mp hmid).2⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hve
          simp only [List.length_dropLast, List.getElem_dropLast] at hk ⊢
          have hmem_k : e_nodes[k]'(by omega) ∈ e_nodes := List.getElem_mem (by omega)
          have hne_dx : e_nodes[k]'(by omega) ≠ dx := fun h => by
            rw [← he_end'] at h
            have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
              (h : e_nodes.get ⟨k, by omega⟩ = e_nodes.get ⟨e_nodes.length - 1, by omega⟩))
            dsimp at hfin; omega
          exact ⟨Or.inr (Or.inl (Or.inr hmem_k)), hne_dx, fun h => hdz_not_e (h ▸ hmem_k),
            hVe_sub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hmem_k))⟩
  have hPu_nodup : Pu.Nodup := List.Nodup.map Sum.inl_injective (hf_nodup.sublist (List.dropLast_sublist _))
  have hPv_nodup : Pv.Nodup := List.Nodup.map Sum.inl_injective (he_nodup.sublist (List.dropLast_sublist _))
  have hA_all := hA_mid.1.glue_twoComp_bridgePaths h1.hB_cog hA_mid_supp hext1.hsuppB
    hA_mid.2.1 hB1_2c Pu Pv (by simp [Pu]; omega) (by simp [Pv]; omega) hPu_nodup hPv_nodup
    (by simp [Pu, hf_start']) (by simp [Pv, he_start']) hSmid_inter_S1
    (fun k hk => by
      simp only [Pu, List.length_map, List.length_dropLast] at hk
      simp only [Pu, List.getElem_map, List.getElem_dropLast]
      exact Or.inr (Or.inr (hFAf_rims k (by omega))))
    (fun k hk => by
      simp only [Pu, List.length_map, List.length_dropLast] at hk
      simp only [Pu, List.getElem_map, List.getElem_dropLast]
      have hbr := h1.ha_bridges (g_nodes.length - 1 - (k + 1)) (by simp [a1']; omega) (by omega)
      simp only [a1'] at hbr
      have h1' : g_nodes[g_nodes.length - 1 - (k + 1)]'(by omega) = f_nodes[k + 1]'(by omega) := by
        simp only [f_nodes, List.getElem_reverse]
      have h2' : g_nodes[g_nodes.length - 1 - (k + 1) + 1]'(by omega) = f_nodes[k]'(by omega) := by
        simp only [f_nodes, List.getElem_reverse]; congr 1; omega
      rw [h1', h2'] at hbr; exact hbr.symm)
    (fun k hk => by
      simp only [Pv, List.length_map, List.length_dropLast] at hk
      simp only [Pv, List.getElem_map, List.getElem_dropLast]
      exact Or.inr (Or.inl (hFAe_rims k (by omega))))
    (fun k hk => by
      simp only [Pv, List.length_map, List.length_dropLast] at hk
      simp only [Pv, List.getElem_map, List.getElem_dropLast]
      have hbr := h1.hc_bridges k (by simp [c1']; omega)
      simpa only [c1', List.getElem_dropLast] using hbr)
  have hS_all_eq : (S' ∪ (Se ∪ Sf)) ∪ S1_raw = (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
    rw [← Finset.coe_union, stellVerts_union, ← Finset.coe_union, stellVerts_union,
        ← Finset.coe_union, stellVerts_union]
    have hV : W2.verts ∪ (Ve ∪ Vf) ∪ T1_raw.verts = T_cur.verts := by
      calc W2.verts ∪ (Ve ∪ Vf) ∪ T1_raw.verts
          = W2.verts ∪ (Ve ∪ (Vf ∪ T1_raw.verts)) := by rw [Finset.union_assoc, Finset.union_assoc]
        _ = W2.verts ∪ W_top.verts := by rw [hVmid_union, hVtop_union]
        _ = T_cur.verts := by rw [Finset.union_comm, hverts_union]
    have hF : W2.innerFaces ∪ (fanFaces_e ∪ fanFaces_f) ∪ T1_raw.innerFaces = T_cur.innerFaces := by
      calc W2.innerFaces ∪ (fanFaces_e ∪ fanFaces_f) ∪ T1_raw.innerFaces
          = W2.innerFaces ∪ (fanFaces_e ∪ (T1_raw.innerFaces ∪ fanFaces_f)) := by
              rw [Finset.union_assoc, Finset.union_assoc, Finset.union_comm fanFaces_f]
        _ = W2.innerFaces ∪ W_top.innerFaces := by rw [hT1_raw_union, Finset.union_comm fanFaces_e, hWmid_union]
        _ = T_cur.innerFaces := by rw [Finset.union_comm, hfaces_union]
    rw [hV, hF]
  -- Glue `B = (B' ⊔ FB_e ⊔ FB_f) ⊔ A1` via ONE `oneSum` at `{origVert aw}`!
  let BL1 := B' ⊔ pendantStar (origVert dz) ef (ef.length - 1) (by omega)
  let BL := BL1 ⊔ pendantStar (origVert dx) ff (ff.length - 1) (by omega)
  let BR1 := A1 ⊔ singleEdgeGraph (origVert et1) (fVert ft1)
  let BR := BR1 ⊔ singleEdgeGraph (origVert fu1) (fVert ffu1)
  have hB_regroup : (B' ⊔ FB_e ⊔ FB_f) ⊔ A1 = BL ⊔ BR := by
    have hle : singleEdgeGraph (origVert fu1) (origVert (f_nodes[ff.length]'(by omega))) ≤ A1 := fun a b hab => by
      rw [hf_fu_eq] at hab
      rcases hab.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hA1_lastRim_f; exact hA1_lastRim_f.symm
    calc (B' ⊔ FB_e ⊔ FB_f) ⊔ A1
        = BL ⊔ (((A1 ⊔ singleEdgeGraph (origVert fu1) (origVert (f_nodes[ff.length]'(by omega)))) ⊔
            singleEdgeGraph (origVert et1) (fVert ft1)) ⊔ singleEdgeGraph (origVert fu1) (fVert ffu1)) := by
            simp only [FB_e, FB_f, BL, BL1]; ac_rfl
      _ = BL ⊔ BR := by rw [sup_eq_left.mpr hle]
  have hdx_S' : origVert dx ∈ S' := (hS'_inter_Sef.symm ▸ Set.mem_insert _ _).1
  have hdz_S' : origVert dz ∈ S' := (hS'_inter_Sef.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)).1
  have hB'_2c : HasTwoCompsSep B' S' (origVert (b_path[0]'(by omega)))
      (origVert (b_path[b_path.length - 1]'(by omega))) := by
    have h0 := h'.hB_2comp; rw [hT_V, hT_F] at h0; exact h0
  have hef_fresh_S' : ∀ (k : ℕ) (hk : k < ef.length), fVert (ef[k]'hk) ∉ S' := fun k hk hmem => by
    simp only [S', Finset.mem_coe, fVert_mem_stellVerts] at hmem
    have hkf : ef[k]'hk ∈ W_top.innerFaces := by
      rw [← hWmid_union]; exact Finset.mem_union_right _ (hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk))
    exact Finset.disjoint_left.mp hfaces_disj hkf hmem
  have hBL1 := h'.hB_cog.attachPendantStar hext'.hsuppB hdz_S' hB'_2c ef hef_nodup hef_fresh_S'
    (ef.length - 1) (by omega)
  have hff_fresh_SL1 : ∀ (k : ℕ) (hk : k < ff.length),
      fVert (ff[k]'hk) ∉ S' ∪ pendantStarVerts ef (ef.length - 1) := fun k hk hmem => by
    have hkf : ff[k]'hk ∈ fanFaces_f := hff_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk)
    rcases hmem with h1' | ⟨j, hj, _, hEq⟩
    · simp only [S', Finset.mem_coe, fVert_mem_stellVerts] at h1'
      have hkf_top : ff[k]'hk ∈ W_top.innerFaces := by
        rw [← hWmid_union, ← hT1_raw_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hkf)
      exact Finset.disjoint_left.mp hfaces_disj hkf_top h1'
    · have hke : ef[j]'hj ∈ fanFaces_e := hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hj)
      have := Sum.inr.inj hEq; rw [this] at hkf
      exact Finset.disjoint_left.mp hdisj_ef hke hkf
  have hBL := hBL1.1.attachPendantStar hBL1.2.1 (Or.inl hdx_S') hBL1.2.2.1 ff hff_nodup hff_fresh_SL1
    (ff.length - 1) (by omega)
  have het1_S1 : origVert et1 ∈ S1_raw := (hext1.hsuppA hA1_lastRim_f).2
  have hfu1_S1 : origVert fu1 ∈ S1_raw := (hext1.hsuppA hA1_lastRim_f).1
  have hft1_not_S1 : fVert ft1 ∉ S1_raw := fun hmem => by
    simp only [S1_raw, Finset.mem_coe, fVert_mem_stellVerts] at hmem
    have hmid : ft1 ∈ W_mid.innerFaces := by rw [← hT1_raw_union]; exact Finset.mem_union_left _ hmem
    exact Finset.disjoint_left.mp hWmid_disj hmid (hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _))
  have hBR1 := h1.hA_cog.attachPendantEdge hext1.hsuppA het1_S1 hft1_not_S1
  have hBR1_supp : SupportedOn BR1 (S1_raw ∪ {fVert ft1}) := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (hext1.hsuppA h).1, Or.inl (hext1.hsuppA h).2⟩
    · exact singleEdgeGraph_supportedOn (Or.inl het1_S1) (Or.inr rfl) h
  have hffu1_not_SR1 : fVert ffu1 ∉ S1_raw ∪ {fVert ft1} := by
    have hkf : ffu1 ∈ fanFaces_f := hff_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    rintro (h1' | h2')
    · simp only [S1_raw, Finset.mem_coe, fVert_mem_stellVerts] at h1'
      exact Finset.disjoint_left.mp hT1_raw_disj h1' hkf
    · have hke : ft1 ∈ fanFaces_e := hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _)
      have := Sum.inr.inj h2'; rw [this] at hkf
      exact Finset.disjoint_left.mp hdisj_ef hke hkf
  have hBR := hBR1.1.attachPendantEdge hBR1_supp (Or.inl hfu1_S1) hffu1_not_SR1
  let SL := (S' ∪ pendantStarVerts ef (ef.length - 1)) ∪ pendantStarVerts ff (ff.length - 1)
  let SR := (S1_raw ∪ {fVert ft1}) ∪ {fVert ffu1}
  have hBR_supp : SupportedOn BR SR := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (hBR1_supp h).1, Or.inl (hBR1_supp h).2⟩
    · exact singleEdgeGraph_supportedOn (Or.inl (Or.inl hfu1_S1)) (Or.inr rfl) h
  have hBR_conn : ConnectedOn BR SR := by
    have hconn1 : ConnectedOn BR1 (S1_raw ∪ {fVert ft1}) := by
      have hU : S1_raw ∪ {fVert ft1} = S1_raw ∪ {origVert et1, fVert ft1} := by
        ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
        exact ⟨by rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr rfl),
               by rintro (h | rfl | rfl); exact Or.inl h; exact Or.inl het1_S1; exact Or.inr rfl⟩
      rw [hU]; exact ConnectedOn.of_sup_overlap (by have h0 := h1.hA_conn; rw [hT1_V, hT1_F] at h0; exact h0)
        (singleEdge_connectedOn Sum.inl_ne_inr) het1_S1 (Or.inl rfl)
    have hU2 : SR = (S1_raw ∪ {fVert ft1}) ∪ {origVert fu1, fVert ffu1} := by
      ext z; simp only [SR, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      exact ⟨by rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr rfl),
             by rintro (h | rfl | rfl); exact Or.inl h; exact Or.inl (Or.inl hfu1_S1); exact Or.inr rfl⟩
    rw [hU2]; exact ConnectedOn.of_sup_overlap hconn1 (singleEdge_connectedOn Sum.inl_ne_inr)
      (Or.inl hfu1_S1) (Or.inl rfl)
  have hSL_inter_SR : SL ∩ SR = {origVert aw} := by
    ext z; cases z with
    | inr f =>
      simp only [SL, SR, pendantStarVerts, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, reduceCtorEq, iff_false, not_and]
      rintro ((hf' | ⟨k, hk, hkt, hEq⟩) | ⟨k, hk, hku, hEq⟩) ((hf1 | hEq2) | hEq3)
      · simp only [S', S1_raw, Finset.mem_coe, fVert_mem_stellVerts] at hf' hf1
        have htop : f ∈ W_top.innerFaces := by
          rw [← hWmid_union, ← hT1_raw_union]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hf1)
        exact Finset.disjoint_left.mp hfaces_disj htop hf'
      · have h0 : f = ft1 := Sum.inr.inj hEq2; subst h0; exact hef_fresh_S' (ef.length - 1) (by omega) hf'
      · have h0 : f = ffu1 := Sum.inr.inj hEq3; subst h0; exact hff_fresh_SL1 (ff.length - 1) (by omega) (Or.inl hf')
      · have h0 : f = ef[k]'hk := Sum.inr.inj hEq; subst h0
        simp only [S1_raw, Finset.mem_coe, fVert_mem_stellVerts] at hf1
        exact Finset.disjoint_left.mp hWmid_disj (by rw [← hT1_raw_union]; exact Finset.mem_union_left _ hf1)
          (hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk))
      · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hef_nodup)
          (Sum.inr.inj (hEq.symm.trans hEq2) : ef.get ⟨k, hk⟩ = ef.get ⟨ef.length - 1, by omega⟩))
        dsimp at hfin; omega
      · have hke : ef[k]'hk ∈ fanFaces_e := hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk)
        have hkf : ffu1 ∈ fanFaces_f := hff_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _)
        have := Sum.inr.inj (hEq.symm.trans hEq3); rw [this] at hke
        exact Finset.disjoint_left.mp hdisj_ef hke hkf
      · have h0 : f = ff[k]'hk := Sum.inr.inj hEq; subst h0
        simp only [S1_raw, Finset.mem_coe, fVert_mem_stellVerts] at hf1
        exact Finset.disjoint_left.mp hT1_raw_disj hf1 (hff_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk))
      · have hkf : ff[k]'hk ∈ fanFaces_f := hff_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk)
        have hke : ft1 ∈ fanFaces_e := hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _)
        have := Sum.inr.inj (hEq.symm.trans hEq2); rw [this] at hkf
        exact Finset.disjoint_left.mp hdisj_ef hke hkf
      · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hff_nodup)
          (Sum.inr.inj (hEq.symm.trans hEq3) : ff.get ⟨k, hk⟩ = ff.get ⟨ff.length - 1, by omega⟩))
        dsimp at hfin; omega
    | inl v0 =>
      simp only [SL, SR, pendantStarVerts, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, reduceCtorEq, and_false, exists_false, or_false,
        S', S1_raw, Finset.mem_coe, origVert_mem_stellVerts, hT1_raw_verts, hWmid_verts,
        Finset.mem_erase, Sum.inl.injEq]
      constructor
      · rintro ⟨hv2, hv_ne_dx, hv_ne_dz, hv_top⟩
        have hP : v0 ∈ P.toFinset := hP_inter ▸ Finset.mem_inter.mpr ⟨hv_top, hv2⟩
        simp only [P, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl
        · exact (hv_ne_dx rfl).elim
        · exact (hv_ne_dz rfl).elim
        · rfl
      · rintro rfl
        exact ⟨(Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : aw ∈ P.toFinset))).2,
          hdx_ne_aw.symm, hdz_ne_aw.symm,
          (Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : aw ∈ P.toFinset))).1⟩
  have hSL_union_SR : SL ∪ SR = (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
    ext z; cases z with
    | inl v0 =>
      simp only [SL, SR, pendantStarVerts, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        reduceCtorEq, and_false, exists_false, or_false, S', S1_raw, Finset.mem_coe,
        origVert_mem_stellVerts, hT1_raw_verts, hWmid_verts, Finset.mem_erase, ← hverts_union, Finset.mem_union]
      constructor
      · rintro (h | ⟨_, _, h⟩); exact Or.inr h; exact Or.inl h
      · rintro (h | h)
        · by_cases h1' : v0 = dx
          · subst h1'; exact Or.inl (Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : dx ∈ P.toFinset))).2
          · by_cases h2' : v0 = dz
            · subst h2'; exact Or.inl (Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : dz ∈ P.toFinset))).2
            · exact Or.inr ⟨h1', h2', h⟩
        · exact Or.inl h
    | inr f =>
      simp only [SL, SR, pendantStarVerts, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        S', S1_raw, Finset.mem_coe, fVert_mem_stellVerts, Sum.inr.injEq,
        ← hfaces_union, ← hWmid_union, ← hT1_raw_union, ← hef_toFinset, ← hff_toFinset,
        Finset.mem_union, List.mem_toFinset, List.mem_iff_getElem]
      constructor
      · rintro (((h | ⟨k, hk, _, rfl⟩) | ⟨k, hk, _, rfl⟩) | ((h | rfl) | rfl))
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨k, hk, rfl⟩))
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr ⟨ef.length - 1, by omega, rfl⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨ff.length - 1, by omega, rfl⟩))
      · rintro (((h | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | h)
        · exact Or.inr (Or.inl (Or.inl h))
        · by_cases hk_last : k = ff.length - 1
          · subst hk_last; exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr ⟨k, hk, by omega, rfl⟩)
        · by_cases hk_last : k = ef.length - 1
          · subst hk_last; exact Or.inr (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inl (Or.inr ⟨k, hk, by omega, rfl⟩))
        · exact Or.inl (Or.inl (Or.inl h))
  have hB_cog : IsCOG ((B' ⊔ FB_e ⊔ FB_f) ⊔ A1) := by
    rw [hB_regroup]; exact hBL.1.oneSum hBR.1 hBL.2.1 hBR_supp hSL_inter_SR.subset
  have hB_2comp : HasTwoCompsSep ((B' ⊔ FB_e ⊔ FB_f) ⊔ A1)
      (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V))
      (origVert (b_path[0]'(by omega))) (origVert (b_path[b_path.length - 1]'(by omega))) := by
    rw [hB_regroup, ← hSL_union_SR]
    exact hBL.2.2.1.oneSum_left hBL.2.1 hBR_supp hSL_inter_SR hBR_conn
  -- Bridge preservation helper in `A`: any outer edge of `T_cur` avoids `dz ∉ T_cur.outerCycle`!
  have hbr_of_out : ∀ {a b : V}, a ∈ T_cur.outerCycle → b ∈ T_cur.outerCycle →
      IsCOGBridge A' (origVert a) (origVert b) →
      IsCOGBridge ((A' ⊔ (FA_e ⊔ FA_f)) ⊔ B1) (origVert a) (origVert b) := by
    intro a b ha_o hb_o hbr
    apply hA_all.2.2.2 _ _
    apply hA_mid.2.2.2.2.1 _ _ hbr
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hdz_not_out (by rw [← Sum.inl.inj h]; exact hb_o)
      · exact hdz_not_out (by rw [← Sum.inl.inj h]; exact ha_o)
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdz_not_out (by rw [← Sum.inl.inj h]; exact ha_o)
      · exact hdz_not_out (by rw [← Sum.inl.inj h]; exact hb_o)
  refine ⟨(A' ⊔ (FA_e ⊔ FA_f)) ⊔ B1, (B' ⊔ FB_e ⊔ FB_f) ⊔ A1,
    ⟨hext, hA_all.1, hB_cog, hS_all_eq ▸ hA_all.2.1, hB_2comp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hbr_of_out (by rw [← pre.get_idxA0]; exact List.get_mem _ _)
      (by rw [← pre.get_idxD (d_path.length - 1) (by omega) (by omega)]; exact List.get_mem _ _)
      h'.ha1_ds_bridge
  · intro i hi hix
    exact hbr_of_out (by rw [← pre.get_idxD i hix (by omega)]; exact List.get_mem _ _)
      (by rw [← pre.get_idxD (i + 1) (by omega) hi]; exact List.get_mem _ _)
      (h'.hd_bridges i hi (by omega))
  · apply hA_all.2.2.1 _ _
    apply hA_mid.2.2.1 _ _ hFAef_side_dxay
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hdz_ne_dx (Sum.inl.inj h).symm
    · exact hdx_ne_aw (Sum.inl.inj h)
  · intro i hi hiy; rw [hB_regroup]
    by_cases hiw : i < w
    · have hbr := h1.hb_bridges (i - y) (by simp [b1']; omega)
      simp only [b1', List.getElem_take, List.getElem_drop] at hbr
      simp_rw [show y + (i - y) = i by omega, show y + (i - y + 1) = i + 1 by omega] at hbr
      exact (hBR.2.2.2 _ _ (hBR1.2.2.2 _ _ hbr)).oneSum_right hBL.2.1 hBR_supp hSL_inter_SR
    · exact (hBL.2.2.2.2.1 _ _ (hBL1.2.2.2.2.1 _ _ (h'.ha_bridges i hi (by omega)))).oneSum_left
        hBL.2.1 hBR_supp hSL_inter_SR
  · intro j hj
    exact hbr_of_out (by rw [← pre.get_idxB j (by omega)]; exact List.get_mem _ _)
      (by rw [← pre.get_idxB (j + 1) hj]; exact List.get_mem _ _)
      (h'.hb_bridges j hj)
  · intro k hk; rw [hB_regroup]
    exact (hBL.2.2.2.2.1 _ _ (hBL1.2.2.2.2.1 _ _ (h'.hc_bridges k hk))).oneSum_left
      hBL.2.1 hBR_supp hSL_inter_SR

end

end OuterplanarPartition
