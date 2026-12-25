import OuterplanarPartition.Outerplanar
import OuterplanarPartition.Stellation

/-!
# High-Level COG Gluing & Invariant Preservation Toolkit

This module builds on `Outerplanar.lean` to provide reusable preservation lemmas for `IsCOG`,
`IsSide`, `IsCOGBridge`, `ConnectedOn`, and `HasTwoCompsSep` under the exact gluing operations
used in Daniel Gonçalves's Properties 13, 14, and 17:

1. `oneSum` preservation: `IsSide.oneSum_left/right`, `IsCOGBridge.oneSum_left/right`,
   `ConnectedOn.of_sup_overlap`, `HasTwoCompsSep.oneSum_left/right`, `singleEdge_isCOG`.
2. `twoSum_side` preservation: `IsSide.twoSum_left/right_of_ne`, `IsCOGBridge.twoSum_left/right_of_ne`,
   `HasTwoCompsSep.twoSum_left/right`, `HasTwoCompsSep.of_sup_conn_left/right`.
3. `IsCOG.glue_twoComp_to_conn`: gluing a 2-component COG `G1` (separating `u` and `v`) to a
   connected COG `G2` along `S1 ∩ S2 = {u, v}` via two `oneSum`s, preserving `IsCOG`,
   `ConnectedOn`, and EVERY `IsSide` and `IsCOGBridge` of both graphs.
4. `attachTriangle_cap` & `attachPendantEdge`: stellation triangle/pendant attachment helpers.
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

section BasicHelpers

variable {V : Type*}

lemma reachable_mono {G H : SimpleGraph V} (hle : G ≤ H) {u v : V}
    (h : G.Reachable u v) : H.Reachable u v := by
  obtain ⟨p⟩ := h
  exact ⟨p.map (SimpleGraph.Hom.ofLE hle)⟩

lemma ConnectedOn.of_sup_overlap {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (h1 : ConnectedOn G1 S1) (h2 : ConnectedOn G2 S2) (hv1 : v ∈ S1) (hv2 : v ∈ S2) :
    ConnectedOn (G1 ⊔ G2) (S1 ∪ S2) := by
  refine ⟨⟨v, Or.inl hv1⟩, fun x hx y hy => ?_⟩
  have hxv : (G1 ⊔ G2).Reachable x v := by
    rcases hx with hx1 | hx2
    · exact reachable_mono le_sup_left (h1.2 x hx1 v hv1)
    · exact reachable_mono le_sup_right (h2.2 x hx2 v hv2)
  have hvy : (G1 ⊔ G2).Reachable v y := by
    rcases hy with hy1 | hy2
    · exact reachable_mono le_sup_left (h1.2 v hv1 y hy1)
    · exact reachable_mono le_sup_right (h2.2 v hv2 y hy2)
  exact hxv.trans hvy

lemma singleEdge_isCOG [Fintype V] [DecidableEq V] {u v : V} (hne : u ≠ v) :
    IsCOG (singleEdgeGraph u v) := by
  refine ⟨?_, ?_⟩
  · rw [isOuterplanar_iff_emb_nat]
    classical
    obtain ⟨e⟩ := Nonempty.intro (Fintype.equivFin V)
    refine ⟨⟨fun x => (e x).val, fun x y h => e.injective (Fin.ext h)⟩, ?_⟩
    intro a b c d hab hcd
    rcases hab.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Crosses]
  · intro x p hp hlen
    have hnd : p.support.tail.Nodup := hp.support_nodup
    have hsub : ∀ w ∈ p.support, w = u ∨ w = v := by
      intro w hw
      have hlen_pos : 0 < p.length := by omega
      cases p with
      | nil => simp at hlen_pos
      | cons hab q =>
        have hstep : ∀ {r s : V} (w0 : (singleEdgeGraph u v).Walk r s),
            (r = u ∨ r = v) → ∀ z ∈ w0.support, z = u ∨ z = v := by
          intro r s w0 hr z hz
          induction w0 with
          | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
          | @cons p1 p2 p3 hp12 _ ih =>
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hr
            · apply ih _ hz'
              rcases hp12.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inr rfl
              · exact Or.inl rfl
        have hx : x = u ∨ x = v := by
          rcases hab.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        exact hstep (Walk.cons hab q) hx w hw
    have hcard : p.support.tail.toFinset.card ≤ 2 := by
      have hsub' : p.support.tail.toFinset ⊆ ({u, v} : Finset V) := by
        intro w hw
        have hmem := List.mem_of_mem_tail (List.mem_toFinset.mp hw)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hsub w hmem
      exact (Finset.card_le_card hsub').trans Finset.card_le_two
    rw [List.toFinset_card_of_nodup hnd, List.length_tail, Walk.length_support] at hcard
    omega

lemma singleEdge_isCOGBridge {u v : V} (hne : u ≠ v) : IsCOGBridge (singleEdgeGraph u v) u v := by
  refine ⟨singleEdgeGraph_self_adj hne, fun w ⟨hwu, hwv⟩ => ?_⟩
  rcases hwu.2 with ⟨_, rfl⟩ | ⟨h1, _⟩
  · rcases hwv.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · exact hne h2.symm
  · exact hne h1

lemma singleEdge_connectedOn {u v : V} (hne : u ≠ v) :
    ConnectedOn (singleEdgeGraph u v) ({u, v} : Set V) := by
  refine ⟨⟨u, Or.inl rfl⟩, fun x hx y hy => ?_⟩
  rcases hx with hx_eq | hx_eq <;> rcases hy with hy_eq | hy_eq
  · rw [hx_eq, hy_eq]
  · rw [hx_eq, hy_eq]; exact (singleEdgeGraph_self_adj hne).reachable
  · rw [hx_eq, hy_eq]; exact ((singleEdgeGraph u v).adj_comm _ _ |>.mp (singleEdgeGraph_self_adj hne)).reachable
  · rw [hx_eq, hy_eq]

end BasicHelpers

/-! ### Preservation under `oneSum` (`S1 ∩ S2 = {v}`) -/

section OneSumPreservation

variable {V : Type*}

lemma common_neighbor_oneSum_left {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {v})
    {x y : V} (hxy : G1.Adj x y) (w : V) :
    ((G1 ⊔ G2).Adj x w ∧ (G1 ⊔ G2).Adj y w) ↔ (G1.Adj x w ∧ G1.Adj y w) := by
  constructor
  · rintro ⟨hxw, hyw⟩
    have hx1 : x ∈ S1 := (h1 hxy).1
    have hy1 : y ∈ S1 := (h1 hxy).2
    have hxy_ne : x ≠ y := G1.ne_of_adj hxy
    have hmem_v : ∀ a : V, a ∈ S1 → a ∈ S2 → a = v := fun a ha1 ha2 => by
      have : a ∈ ({v} : Set V) := hinter ▸ ⟨ha1, ha2⟩
      exact this
    have hnot2 : ∀ a b : V, a ∈ S1 → a ≠ v → ¬ G2.Adj a b := fun a b ha hav hab2 =>
      hav (hmem_v a ha (h2 hab2).1)
    rcases hxw with hx1w | hx2w <;> rcases hyw with hy1w | hy2w
    · exact ⟨hx1w, hy1w⟩
    · exfalso
      have hyv : y = v := by by_contra h; exact hnot2 y w hy1 h hy2w
      have hwv : w = v := hmem_v w (h1 hx1w).2 (h2 hy2w).2
      rw [hyv, hwv] at hy2w
      exact G2.loopless.irrefl v hy2w
    · exfalso
      have hxv : x = v := by by_contra h; exact hnot2 x w hx1 h hx2w
      have hwv : w = v := hmem_v w (h1 hy1w).2 (h2 hx2w).2
      rw [hxv, hwv] at hx2w
      exact G2.loopless.irrefl v hx2w
    · exfalso
      have hxv : x = v := by by_contra h; exact hnot2 x w hx1 h hx2w
      have hyv : y = v := by by_contra h; exact hnot2 y w hy1 h hy2w
      exact hxy_ne (hxv.trans hyv.symm)
  · rintro ⟨hxw, hyw⟩; exact ⟨Or.inl hxw, Or.inl hyw⟩

lemma IsSide.oneSum_left {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {v})
    {x y : V} (hside : IsSide G1 x y) : IsSide (G1 ⊔ G2) x y := by
  refine ⟨Or.inl hside.1, fun w1 w2 h1a h1b h2a h2b => ?_⟩
  have ⟨a1, b1⟩ := (common_neighbor_oneSum_left h1 h2 hinter hside.1 w1).mp ⟨h1a, h1b⟩
  have ⟨a2, b2⟩ := (common_neighbor_oneSum_left h1 h2 hinter hside.1 w2).mp ⟨h2a, h2b⟩
  exact hside.2 w1 w2 a1 b1 a2 b2

lemma IsSide.oneSum_right {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {v})
    {x y : V} (hside : IsSide G2 x y) : IsSide (G1 ⊔ G2) x y := by
  rw [sup_comm]
  exact hside.oneSum_left h2 h1 (by rw [Set.inter_comm, hinter])

lemma IsCOGBridge.oneSum_left {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {v})
    {x y : V} (hbr : IsCOGBridge G1 x y) : IsCOGBridge (G1 ⊔ G2) x y := by
  refine ⟨Or.inl hbr.1, fun w ⟨hxw, hyw⟩ => ?_⟩
  exact hbr.2 w ((common_neighbor_oneSum_left h1 h2 hinter hbr.1 w).mp ⟨hxw, hyw⟩)

lemma IsCOGBridge.oneSum_right {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {v})
    {x y : V} (hbr : IsCOGBridge G2 x y) : IsCOGBridge (G1 ⊔ G2) x y := by
  rw [sup_comm]
  exact hbr.oneSum_left h2 h1 (by rw [Set.inter_comm, hinter])

/-- In `G1 ⊔ G2` with `S1 ∩ S2 = {v}`, reachability between vertices of `S1` coincides with
reachability in `G1`. -/
lemma reachable_oneSum_left_iff {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {v})
    {x y : V} (hx : x ∈ S1) (hy : y ∈ S1) :
    (G1 ⊔ G2).Reachable x y ↔ G1.Reachable x y := by
  constructor
  · intro ⟨p⟩
    classical
    let proj : V → V := fun z => if z ∈ S1 then z else v
    have hmem_v : ∀ a : V, a ∈ S1 → a ∈ S2 → a = v := fun a ha1 ha2 => by
      have : a ∈ ({v} : Set V) := hinter ▸ ⟨ha1, ha2⟩
      exact this
    have hproj_step : ∀ {a b : V}, (G1 ⊔ G2).Adj a b → G1.Reachable (proj a) (proj b) := by
      intro a b hab
      rcases hab with h1ab | h2ab
      · have ha : a ∈ S1 := (h1 h1ab).1
        have hb : b ∈ S1 := (h1 h1ab).2
        simp only [proj, ha, hb, ↓reduceIte]
        exact h1ab.reachable
      · have ha2 : a ∈ S2 := (h2 h2ab).1
        have hb2 : b ∈ S2 := (h2 h2ab).2
        have hpa : proj a = v := by
          dsimp only [proj]; split_ifs with ha1
          · exact hmem_v a ha1 ha2
          · rfl
        have hpb : proj b = v := by
          dsimp only [proj]; split_ifs with hb1
          · exact hmem_v b hb1 hb2
          · rfl
        rw [hpa, hpb]
    have hwalk : ∀ {a b : V} (q : (G1 ⊔ G2).Walk a b), G1.Reachable (proj a) (proj b) := by
      intro a b q
      induction q with
      | nil => exact Reachable.rfl
      | cons hab _ ih => exact (hproj_step hab).trans ih
    have := hwalk p
    simpa only [proj, hx, hy, ↓reduceIte] using this
  · exact reachable_mono le_sup_left

lemma HasTwoCompsSep.oneSum_left {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v b1 bq : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {v})
    (h2c : HasTwoCompsSep G1 S1 b1 bq) (hconn2 : ConnectedOn G2 S2) :
    HasTwoCompsSep (G1 ⊔ G2) (S1 ∪ S2) b1 bq := by
  have hv_inter : v ∈ S1 ∩ S2 := hinter.symm ▸ Set.mem_singleton v
  have hv1 : v ∈ S1 := hv_inter.1
  have hv2 : v ∈ S2 := hv_inter.2
  refine ⟨Or.inl h2c.1, Or.inl h2c.2.1, ?_, ?_⟩
  · intro hr
    exact h2c.2.2.1 ((reachable_oneSum_left_iff h1 h2 hinter h2c.1 h2c.2.1).mp hr)
  · intro x hx
    rcases hx with hx1 | hx2
    · rcases h2c.2.2.2 x hx1 with h | h
      · exact Or.inl (reachable_mono le_sup_left h)
      · exact Or.inr (reachable_mono le_sup_left h)
    · have hxv : (G1 ⊔ G2).Reachable x v := reachable_mono le_sup_right (hconn2.2 x hx2 v hv2)
      rcases h2c.2.2.2 v hv1 with h | h
      · exact Or.inl (hxv.trans (reachable_mono le_sup_left h))
      · exact Or.inr (hxv.trans (reachable_mono le_sup_left h))

lemma HasTwoCompsSep.oneSum_right {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v b1 bq : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {v})
    (hconn1 : ConnectedOn G1 S1) (h2c : HasTwoCompsSep G2 S2 b1 bq) :
    HasTwoCompsSep (G1 ⊔ G2) (S1 ∪ S2) b1 bq := by
  rw [sup_comm, Set.union_comm]
  exact h2c.oneSum_left h2 h1 (by rw [Set.inter_comm, hinter]) hconn1

end OneSumPreservation

/-! ### Pattern I: Gluing a 2-Component COG to a Connected COG at 2 Separated Vertices -/

section GlueTwoCompToConn

variable {V : Type*} [Fintype V]

/-- Split a 2-component graph `G1` (`HasTwoCompsSep G1 S1 u v`) into its two disjoint components
`G1_u` on `C_u` and `G1_v` on `C_v`, then glue to a connected COG `G2` (`S1 ∩ S2 = {u, v}`) via
two `oneSum`s. Proves `IsCOG`, `ConnectedOn`, and preserves EVERY `IsSide` and `IsCOGBridge`! -/
theorem IsCOG.glue_twoComp_to_conn {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (hG1 : IsCOG G1) (hG2 : IsCOG G2)
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (hinter : S1 ∩ S2 = {u, v})
    (h2c : HasTwoCompsSep G1 S1 u v)
    (hconn2 : ConnectedOn G2 S2) :
    IsCOG (G1 ⊔ G2) ∧
    ConnectedOn (G1 ⊔ G2) (S1 ∪ S2) ∧
    (∀ x y : V, IsSide G1 x y → IsSide (G1 ⊔ G2) x y) ∧
    (∀ x y : V, IsCOGBridge G1 x y → IsCOGBridge (G1 ⊔ G2) x y) ∧
    (∀ x y : V, IsSide G2 x y → IsSide (G1 ⊔ G2) x y) ∧
    (∀ x y : V, IsCOGBridge G2 x y → IsCOGBridge (G1 ⊔ G2) x y) := by
  have hu_inter : u ∈ S1 ∩ S2 := hinter.symm ▸ (Set.mem_insert u {v})
  have hv_inter : v ∈ S1 ∩ S2 := hinter.symm ▸ (Set.mem_insert_of_mem u (Set.mem_singleton v))
  let Cu : Set V := {z ∈ S1 | G1.Reachable u z}
  let Cv : Set V := {z ∈ S1 | G1.Reachable v z}
  let Gu := restrictSet G1 Cu
  let Gv := restrictSet G1 Cv
  have hu_Cu : u ∈ Cu := ⟨h2c.1, Reachable.rfl⟩
  have hv_Cv : v ∈ Cv := ⟨h2c.2.1, Reachable.rfl⟩
  have hu_not_Cv : u ∉ Cv := fun ⟨_, hr⟩ => h2c.2.2.1 hr.symm
  have hv_not_Cu : v ∉ Cu := fun ⟨_, hr⟩ => h2c.2.2.1 hr
  have hCu_disj_Cv : Disjoint Cu Cv := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    exact h2c.2.2.1 (hzu.2.trans hzv.2.symm)
  have hCu_union_Cv : Cu ∪ Cv = S1 := by
    ext z; constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      rcases h2c.2.2.2 z hz with h | h
      · exact Or.inl ⟨hz, h.symm⟩
      · exact Or.inr ⟨hz, h.symm⟩
  have hG1_eq : G1 = Gu ⊔ Gv := by
    ext x y; constructor
    · intro hxy
      have hx1 : x ∈ S1 := (h1 hxy).1
      have hy1 : y ∈ S1 := (h1 hxy).2
      rcases h2c.2.2.2 x hx1 with hxu | hxv
      · exact Or.inl ⟨hxy, ⟨hx1, hxu.symm⟩, ⟨hy1, hxu.symm.trans hxy.reachable⟩⟩
      · exact Or.inr ⟨hxy, ⟨hx1, hxv.symm⟩, ⟨hy1, hxv.symm.trans hxy.reachable⟩⟩
    · rintro (h | h) <;> exact h.1
  have hCu_inter_S2 : Cu ∩ S2 = {u} := by
    ext z; constructor
    · rintro ⟨hzu, hz2⟩
      have hz_uv : z ∈ ({u, v} : Set V) := hinter ▸ ⟨hzu.1, hz2⟩
      rcases hz_uv with rfl | rfl
      · rfl
      · exact (hv_not_Cu hzu).elim
    · rintro rfl
      exact ⟨hu_Cu, hu_inter.2⟩
  have hCv_inter : Cv ∩ (Cu ∪ S2) = {v} := by
    ext z; constructor
    · rintro ⟨hzv, hzu | hz2⟩
      · exact (Set.disjoint_left.mp hCu_disj_Cv hzu hzv).elim
      · have hz_uv : z ∈ ({u, v} : Set V) := hinter ▸ ⟨hzv.1, hz2⟩
        rcases hz_uv with rfl | rfl
        · exact (hu_not_Cv hzv).elim
        · rfl
    · rintro rfl
      exact ⟨hv_Cv, Or.inr hv_inter.2⟩
  have hGu_cog : IsCOG Gu := hG1.restrictSet_isCOG Cu
  have hGv_cog : IsCOG Gv := hG1.restrictSet_isCOG Cv
  have hGu_supp : SupportedOn Gu Cu := restrictSet_supportedOn G1 Cu
  have hGv_supp : SupportedOn Gv Cv := restrictSet_supportedOn G1 Cv
  have h12_cog : IsCOG (Gu ⊔ G2) := hGu_cog.oneSum hG2 hGu_supp h2 hCu_inter_S2.subset
  have h12_supp : SupportedOn (Gu ⊔ G2) (Cu ∪ S2) := fun x y h => by
    rcases h with h | h
    · exact ⟨Or.inl (hGu_supp h).1, Or.inl (hGu_supp h).2⟩
    · exact ⟨Or.inr (h2 h).1, Or.inr (h2 h).2⟩
  have hall_eq : G1 ⊔ G2 = Gv ⊔ (Gu ⊔ G2) := by
    rw [hG1_eq, sup_comm Gu Gv, sup_assoc]
  have hS_eq : S1 ∪ S2 = Cv ∪ (Cu ∪ S2) := by
    rw [← hCu_union_Cv, Set.union_comm Cu Cv, Set.union_assoc]
  have hall_cog : IsCOG (G1 ⊔ G2) := by
    rw [hall_eq]; exact hGv_cog.oneSum h12_cog hGv_supp h12_supp hCv_inter.subset
  have hGu_conn : ConnectedOn Gu Cu := by
    have hreach_Cu : ∀ z ∈ Cu, Gu.Reachable u z := by
      intro z hz
      obtain ⟨p⟩ := hz.2
      have hsub : ∀ {a b : V} (q : G1.Walk a b), a ∈ Cu → Gu.Reachable a b := by
        intro a b q
        induction q with
        | nil => intro _; exact Reachable.rfl
        | @cons a1 a2 a3 h12 _ ih =>
          intro ha1
          have ha2 : a2 ∈ Cu := ⟨(h1 h12).2, ha1.2.trans h12.reachable⟩
          exact (show Gu.Adj a1 a2 from ⟨h12, ha1, ha2⟩).reachable.trans (ih ha2)
      exact hsub p hu_Cu
    exact ⟨⟨u, hu_Cu⟩, fun x hx y hy => (hreach_Cu x hx).symm.trans (hreach_Cu y hy)⟩
  have hGv_conn : ConnectedOn Gv Cv := by
    have hreach_Cv : ∀ z ∈ Cv, Gv.Reachable v z := by
      intro z hz
      obtain ⟨p⟩ := hz.2
      have hsub : ∀ {a b : V} (q : G1.Walk a b), a ∈ Cv → Gv.Reachable a b := by
        intro a b q
        induction q with
        | nil => intro _; exact Reachable.rfl
        | @cons a1 a2 a3 h12 _ ih =>
          intro ha1
          have ha2 : a2 ∈ Cv := ⟨(h1 h12).2, ha1.2.trans h12.reachable⟩
          exact (show Gv.Adj a1 a2 from ⟨h12, ha1, ha2⟩).reachable.trans (ih ha2)
      exact hsub p hv_Cv
    exact ⟨⟨v, hv_Cv⟩, fun x hx y hy => (hreach_Cv x hx).symm.trans (hreach_Cv y hy)⟩
  have hall_conn : ConnectedOn (G1 ⊔ G2) (S1 ∪ S2) := by
    rw [hall_eq, hS_eq]
    have h12_conn : ConnectedOn (Gu ⊔ G2) (Cu ∪ S2) :=
      ConnectedOn.of_sup_overlap hGu_conn hconn2 hu_Cu hu_inter.2
    exact ConnectedOn.of_sup_overlap hGv_conn h12_conn hv_Cv (Or.inr hv_inter.2)
  have hside1 : ∀ x y : V, IsSide G1 x y → IsSide (G1 ⊔ G2) x y := by
    intro x y hs
    rw [hall_eq]
    have hx1 := (h1 hs.1).1
    have hy1 := (h1 hs.1).2
    rcases h2c.2.2.2 x hx1 with hxu | hxv
    · have hxy_u : Gu.Adj x y := ⟨hs.1, ⟨hx1, hxu.symm⟩, ⟨hy1, hxu.symm.trans hs.1.reachable⟩⟩
      have hsu : IsSide Gu x y := ⟨hxy_u, fun w1 w2 a1 b1 a2 b2 => hs.2 w1 w2 a1.1 b1.1 a2.1 b2.1⟩
      exact (hsu.oneSum_left hGu_supp h2 hCu_inter_S2).oneSum_right hGv_supp h12_supp hCv_inter
    · have hxy_v : Gv.Adj x y := ⟨hs.1, ⟨hx1, hxv.symm⟩, ⟨hy1, hxv.symm.trans hs.1.reachable⟩⟩
      have hsv : IsSide Gv x y := ⟨hxy_v, fun w1 w2 a1 b1 a2 b2 => hs.2 w1 w2 a1.1 b1.1 a2.1 b2.1⟩
      exact hsv.oneSum_left hGv_supp h12_supp hCv_inter
  have hbr1 : ∀ x y : V, IsCOGBridge G1 x y → IsCOGBridge (G1 ⊔ G2) x y := by
    intro x y hb
    rw [hall_eq]
    have hx1 := (h1 hb.1).1
    have hy1 := (h1 hb.1).2
    rcases h2c.2.2.2 x hx1 with hxu | hxv
    · have hxy_u : Gu.Adj x y := ⟨hb.1, ⟨hx1, hxu.symm⟩, ⟨hy1, hxu.symm.trans hb.1.reachable⟩⟩
      have hbu : IsCOGBridge Gu x y := ⟨hxy_u, fun w ⟨a, b⟩ => hb.2 w ⟨a.1, b.1⟩⟩
      exact (hbu.oneSum_left hGu_supp h2 hCu_inter_S2).oneSum_right hGv_supp h12_supp hCv_inter
    · have hxy_v : Gv.Adj x y := ⟨hb.1, ⟨hx1, hxv.symm⟩, ⟨hy1, hxv.symm.trans hb.1.reachable⟩⟩
      have hbv : IsCOGBridge Gv x y := ⟨hxy_v, fun w ⟨a, b⟩ => hb.2 w ⟨a.1, b.1⟩⟩
      exact hbv.oneSum_left hGv_supp h12_supp hCv_inter
  have hside2 : ∀ x y : V, IsSide G2 x y → IsSide (G1 ⊔ G2) x y := fun x y hs => by
    rw [hall_eq]
    exact (hs.oneSum_right hGu_supp h2 hCu_inter_S2).oneSum_right hGv_supp h12_supp hCv_inter
  have hbr2 : ∀ x y : V, IsCOGBridge G2 x y → IsCOGBridge (G1 ⊔ G2) x y := fun x y hb => by
    rw [hall_eq]
    exact (hb.oneSum_right hGu_supp h2 hCu_inter_S2).oneSum_right hGv_supp h12_supp hCv_inter
  exact ⟨hall_cog, hall_conn, hside1, hbr1, hside2, hbr2⟩

end GlueTwoCompToConn

/-! ### Preservation under `twoSum_side` (`S1 ∩ S2 = {u, v}`) -/

section TwoSumPreservation

variable {V : Type*}

lemma common_neighbor_twoSum_left_of_bridge {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) (hbr2 : IsCOGBridge G2 u v)
    {x y : V} (hxy : G1.Adj x y) (w : V)
    (hxw : (G1 ⊔ G2).Adj x w) (hyw : (G1 ⊔ G2).Adj y w) :
    G1.Adj x w ∧ G1.Adj y w := by
  by_cases hsame : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp hsame with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
    · rw [hxu] at hxw ⊢; rw [hyv] at hyw ⊢
      rcases hxw with hx1 | hx2 <;> rcases hyw with hy1 | hy2
      · exact ⟨hx1, hy1⟩
      · exfalso
        have hw : w ∈ ({u, v} : Set V) := hinter ▸ ⟨(h1 hx1).2, (h2 hy2).2⟩
        rcases hw with hwu | hwv
        · rw [hwu] at hx1; exact G1.loopless.irrefl u hx1
        · rw [hwv] at hy2; exact G2.loopless.irrefl v hy2
      · exfalso
        have hw : w ∈ ({u, v} : Set V) := hinter ▸ ⟨(h1 hy1).2, (h2 hx2).2⟩
        rcases hw with hwu | hwv
        · rw [hwu] at hx2; exact G2.loopless.irrefl u hx2
        · rw [hwv] at hy1; exact G1.loopless.irrefl v hy1
      · exact (hbr2.2 w ⟨hx2, hy2⟩).elim
    · rw [hxv] at hxw ⊢; rw [hyu] at hyw ⊢
      rcases hxw with hx1 | hx2 <;> rcases hyw with hy1 | hy2
      · exact ⟨hx1, hy1⟩
      · exfalso
        have hw : w ∈ ({u, v} : Set V) := hinter ▸ ⟨(h1 hx1).2, (h2 hy2).2⟩
        rcases hw with hwu | hwv
        · rw [hwu] at hy2; exact G2.loopless.irrefl u hy2
        · rw [hwv] at hx1; exact G1.loopless.irrefl v hx1
      · exfalso
        have hw : w ∈ ({u, v} : Set V) := hinter ▸ ⟨(h1 hy1).2, (h2 hx2).2⟩
        rcases hw with hwu | hwv
        · rw [hwu] at hy1; exact G1.loopless.irrefl u hy1
        · rw [hwv] at hx2; exact G2.loopless.irrefl v hx2
      · exact (hbr2.2 w ⟨hy2, hx2⟩).elim
  · exact common_neighbor_twoSum_left h1 h2 hinter.subset huv1 hxy hsame hxw hyw

lemma IsSide.twoSum_left {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) (hbr2 : IsCOGBridge G2 u v) {x y : V} (hside : IsSide G1 x y) :
    IsSide (G1 ⊔ G2) x y := by
  refine ⟨Or.inl hside.1, fun w1 w2 h1a h1b h2a h2b => ?_⟩
  have ⟨a1, b1⟩ := common_neighbor_twoSum_left_of_bridge h1 h2 hinter huv1 hbr2 hside.1 w1 h1a h1b
  have ⟨a2, b2⟩ := common_neighbor_twoSum_left_of_bridge h1 h2 hinter huv1 hbr2 hside.1 w2 h2a h2b
  exact hside.2 w1 w2 a1 b1 a2 b2

lemma IsCOGBridge.twoSum_left {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) (hbr2 : IsCOGBridge G2 u v) {x y : V} (hbr : IsCOGBridge G1 x y) :
    IsCOGBridge (G1 ⊔ G2) x y := by
  refine ⟨Or.inl hbr.1, fun w ⟨hxw, hyw⟩ => ?_⟩
  exact hbr.2 w (common_neighbor_twoSum_left_of_bridge h1 h2 hinter huv1 hbr2 hbr.1 w hxw hyw)

lemma common_neighbor_twoSum_right_of_ne {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (hbr2 : IsCOGBridge G2 u v)
    {x y : V} (hxy : G2.Adj x y) (hne : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
    (w : V) (hxw : (G1 ⊔ G2).Adj x w) (hyw : (G1 ⊔ G2).Adj y w) :
    G2.Adj x w ∧ G2.Adj y w := by
  have hx2 : x ∈ S2 := (h2 hxy).1
  have hy2 : y ∈ S2 := (h2 hxy).2
  have hxy_ne : x ≠ y := G2.ne_of_adj hxy
  have hnot1 : ∀ a b : V, a ∈ S2 → a ≠ u → a ≠ v → ¬ G1.Adj a b := fun a b ha hau hav hab1 => by
    have ha1 : a ∈ S1 := (h1 hab1).1
    have : a ∈ ({u, v} : Set V) := hinter ▸ ⟨ha1, ha⟩
    rcases this with rfl | rfl
    · exact hau rfl
    · exact hav rfl
  have hex_not : (x ≠ u ∧ x ≠ v) ∨ (y ≠ u ∧ y ≠ v) := by
    by_contra h; push Not at h
    rcases h with ⟨h1', h2'⟩
    by_cases hxu : x = u
    · by_cases hyu : y = u
      · exact hxy_ne (hxu.trans hyu.symm)
      · exact hne (Or.inl ⟨hxu, h2' hyu⟩)
    · have hxv := h1' hxu
      by_cases hyu : y = u
      · exact hne (Or.inr ⟨hxv, hyu⟩)
      · exact hxy_ne (hxv.trans (h2' hyu).symm)
  rcases hxw with hx1w | hx2w <;> rcases hyw with hy1w | hy2w
  · exfalso
    rcases hex_not with ⟨hxu, hxv⟩ | ⟨hyu, hyv⟩
    · exact hnot1 x w hx2 hxu hxv hx1w
    · exact hnot1 y w hy2 hyu hyv hy1w
  · exfalso
    have hw_uv : w ∈ ({u, v} : Set V) := hinter ▸ ⟨(h1 hx1w).2, (h2 hy2w).2⟩
    have hx_uv : x ∈ ({u, v} : Set V) := hinter ▸ ⟨(h1 hx1w).1, hx2⟩
    have hxw_ne : x ≠ w := G1.ne_of_adj hx1w
    rcases hx_uv with rfl | rfl <;> rcases hw_uv with rfl | rfl
    · exact hxw_ne rfl
    · exact hbr2.2 y ⟨hxy, (G2.adj_comm _ _).mp hy2w⟩
    · exact hbr2.2 y ⟨(G2.adj_comm _ _).mp hy2w, hxy⟩
    · exact hxw_ne rfl
  · exfalso
    have hw_uv : w ∈ ({u, v} : Set V) := hinter ▸ ⟨(h1 hy1w).2, (h2 hx2w).2⟩
    have hy_uv : y ∈ ({u, v} : Set V) := hinter ▸ ⟨(h1 hy1w).1, hy2⟩
    have hyw_ne : y ≠ w := G1.ne_of_adj hy1w
    rcases hy_uv with rfl | rfl <;> rcases hw_uv with rfl | rfl
    · exact hyw_ne rfl
    · exact hbr2.2 x ⟨(G2.adj_comm _ _).mp hxy, (G2.adj_comm _ _).mp hx2w⟩
    · exact hbr2.2 x ⟨(G2.adj_comm _ _).mp hx2w, (G2.adj_comm _ _).mp hxy⟩
    · exact hyw_ne rfl
  · exact ⟨hx2w, hy2w⟩

lemma IsSide.twoSum_right_of_ne {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (hbr2 : IsCOGBridge G2 u v) {x y : V} (hside : IsSide G2 x y)
    (hne : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :
    IsSide (G1 ⊔ G2) x y := by
  refine ⟨Or.inr hside.1, fun w1 w2 h1a h1b h2a h2b => ?_⟩
  have ⟨a1, b1⟩ := common_neighbor_twoSum_right_of_ne h1 h2 hinter hbr2 hside.1 hne w1 h1a h1b
  have ⟨a2, b2⟩ := common_neighbor_twoSum_right_of_ne h1 h2 hinter hbr2 hside.1 hne w2 h2a h2b
  exact hside.2 w1 w2 a1 b1 a2 b2

lemma IsCOGBridge.twoSum_right_of_ne {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (hbr2 : IsCOGBridge G2 u v) {x y : V} (hbr : IsCOGBridge G2 x y)
    (hne : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :
    IsCOGBridge (G1 ⊔ G2) x y := by
  refine ⟨Or.inr hbr.1, fun w ⟨hxw, hyw⟩ => ?_⟩
  exact hbr.2 w (common_neighbor_twoSum_right_of_ne h1 h2 hinter hbr2 hbr.1 hne w hxw hyw)

/-- General connectivity projection lemma: if `S1 ∩ S2 ⊆ C` where `G2` already connects all pairs
in `C` (e.g. a shared edge `{u, v}` or shared path `P` in `G2`), then reachability inside `S2` in
`G1 ⊔ G2` coincides with reachability in `G2`. -/
lemma reachable_sup_of_inter_connected_right {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    {r : V} (hinter_conn : ∀ z ∈ S1 ∩ S2, G2.Reachable r z)
    {x y : V} (hx : x ∈ S2) (hy : y ∈ S2) :
    (G1 ⊔ G2).Reachable x y ↔ G2.Reachable x y := by
  constructor
  · intro ⟨p⟩
    classical
    let proj : V → V := fun z => if z ∈ S2 then z else r
    have hproj_step : ∀ {a b : V}, (G1 ⊔ G2).Adj a b → G2.Reachable (proj a) (proj b) := by
      intro a b hab
      rcases hab with h1ab | h2ab
      · have ha1 : a ∈ S1 := (h1 h1ab).1
        have hb1 : b ∈ S1 := (h1 h1ab).2
        have hpa : G2.Reachable r (proj a) := by
          dsimp only [proj]; split_ifs with ha2
          · exact hinter_conn a ⟨ha1, ha2⟩
          · exact Reachable.rfl
        have hpb : G2.Reachable r (proj b) := by
          dsimp only [proj]; split_ifs with hb2
          · exact hinter_conn b ⟨hb1, hb2⟩
          · exact Reachable.rfl
        exact hpa.symm.trans hpb
      · have ha2 : a ∈ S2 := (h2 h2ab).1
        have hb2 : b ∈ S2 := (h2 h2ab).2
        simp only [proj, ha2, hb2, ↓reduceIte]
        exact h2ab.reachable
    have hwalk : ∀ {a b : V} (q : (G1 ⊔ G2).Walk a b), G2.Reachable (proj a) (proj b) := by
      intro a b q
      induction q with
      | nil => exact Reachable.rfl
      | cons hab _ ih => exact (hproj_step hab).trans ih
    have := hwalk p
    simpa only [proj, hx, hy, ↓reduceIte] using this
  · exact reachable_mono le_sup_right

lemma HasTwoCompsSep.of_sup_conn_left {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {r b1 bq : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (hr1 : r ∈ S1) (hr2 : r ∈ S2)
    (hinter_conn : ∀ z ∈ S1 ∩ S2, G2.Reachable r z)
    (hconn1 : ConnectedOn G1 S1) (h2c2 : HasTwoCompsSep G2 S2 b1 bq) :
    HasTwoCompsSep (G1 ⊔ G2) (S1 ∪ S2) b1 bq := by
  refine ⟨Or.inr h2c2.1, Or.inr h2c2.2.1, ?_, ?_⟩
  · intro hr
    exact h2c2.2.2.1 ((reachable_sup_of_inter_connected_right h1 h2 hinter_conn h2c2.1 h2c2.2.1).mp hr)
  · intro x hx
    rcases hx with hx1 | hx2
    · have hxr : (G1 ⊔ G2).Reachable x r := reachable_mono le_sup_left (hconn1.2 x hx1 r hr1)
      rcases h2c2.2.2.2 r hr2 with h | h
      · exact Or.inl (hxr.trans (reachable_mono le_sup_right h))
      · exact Or.inr (hxr.trans (reachable_mono le_sup_right h))
    · rcases h2c2.2.2.2 x hx2 with h | h
      · exact Or.inl (reachable_mono le_sup_right h)
      · exact Or.inr (reachable_mono le_sup_right h)

lemma HasTwoCompsSep.of_sup_conn_right {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {r b1 bq : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (hr1 : r ∈ S1) (hr2 : r ∈ S2)
    (hinter_conn : ∀ z ∈ S1 ∩ S2, G1.Reachable r z)
    (h2c1 : HasTwoCompsSep G1 S1 b1 bq) (hconn2 : ConnectedOn G2 S2) :
    HasTwoCompsSep (G1 ⊔ G2) (S1 ∪ S2) b1 bq := by
  rw [sup_comm, Set.union_comm]
  exact h2c1.of_sup_conn_left h2 h1 hr2 hr1 (fun z hz => hinter_conn z ⟨hz.2, hz.1⟩) hconn2

lemma HasTwoCompsSep.twoSum_right {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v b1 bq : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv2 : G2.Adj u v) (hconn1 : ConnectedOn G1 S1) (h2c2 : HasTwoCompsSep G2 S2 b1 bq) :
    HasTwoCompsSep (G1 ⊔ G2) (S1 ∪ S2) b1 bq := by
  have hu_inter : u ∈ S1 ∩ S2 := hinter.symm ▸ (Set.mem_insert u {v})
  refine h2c2.of_sup_conn_left h1 h2 hu_inter.1 hu_inter.2 (fun z hz => ?_) hconn1
  have hz' : z ∈ ({u, v} : Set V) := hinter ▸ hz
  rcases hz' with rfl | rfl
  · exact Reachable.rfl
  · exact huv2.reachable

lemma HasTwoCompsSep.twoSum_left {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v b1 bq : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) (h2c1 : HasTwoCompsSep G1 S1 b1 bq) (hconn2 : ConnectedOn G2 S2) :
    HasTwoCompsSep (G1 ⊔ G2) (S1 ∪ S2) b1 bq := by
  rw [sup_comm, Set.union_comm]
  exact h2c1.twoSum_right h2 h1 (by rw [Set.inter_comm, hinter]) huv1 hconn2

end TwoSumPreservation

/-! ### Attaching Triangles and Pendant Edges (Stellation Helpers) -/

section AttachTriangleHelpers

variable {V : Type*}

/-- Graph of the two new edges `{u, w}` and `{v, w}` attaching a fresh vertex `w` to an edge `{u, v}`. -/
def triangleCap (u v w : V) : SimpleGraph V :=
  singleEdgeGraph u w ⊔ singleEdgeGraph v w

lemma triangleCap_supportedOn {u v w : V} {S : Set V} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
    SupportedOn (triangleCap u v w) S := fun x y h => by
  rcases h with h | h
  · exact singleEdgeGraph_supportedOn hu hw h
  · exact singleEdgeGraph_supportedOn hv hw h

lemma IsCOG.attachTriangle_cap [Fintype V] {G : SimpleGraph V} {S : Set V} {u v w : V}
    (hG : IsCOG G) (hS : SupportedOn G S) (hside : IsSide G u v)
    (hw_not : w ∉ S) :
    IsCOG (G ⊔ triangleCap u v w) ∧
    IsSide (G ⊔ triangleCap u v w) u w ∧
    IsSide (G ⊔ triangleCap u v w) v w ∧
    (∀ x y : V, IsSide G x y → ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) → IsSide (G ⊔ triangleCap u v w) x y) ∧
    (∀ x y : V, IsCOGBridge G x y → ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) → IsCOGBridge (G ⊔ triangleCap u v w) x y) ∧
    (IsCOGBridge G u v → IsSide (G ⊔ triangleCap u v w) u v) := by
  have huS : u ∈ S := (hS hside.1).1
  have hvS : v ∈ S := (hS hside.1).2
  have huw : u ≠ w := fun h => hw_not (h ▸ huS)
  have hvw : v ≠ w := fun h => hw_not (h ▸ hvS)
  have huv : u ≠ v := G.ne_of_adj hside.1
  have hcap_eq : G ⊔ triangleCap u v w = G ⊔ SimpleGraph.fromEdgeSet {s(u, v), s(u, w), s(v, w)} := by
    ext x y
    simp only [SimpleGraph.sup_adj, triangleCap, singleEdgeGraph, SimpleGraph.fromEdgeSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
    constructor
    · rintro (h | (⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩))
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)), huw⟩
      · exact Or.inr ⟨Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)), huw.symm⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hvw⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hvw.symm⟩
    · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
      · exact Or.inl h
      · exact Or.inl hside.1
      · exact Or.inl hside.1.symm
      · exact Or.inr (Or.inl ⟨huw, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨huw, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨hvw, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨hvw, Or.inr ⟨rfl, rfl⟩⟩)
  have hcog : IsCOG (G ⊔ triangleCap u v w) := by
    rw [hcap_eq]; exact hG.attachTriangle_side hS hside hw_not
  have hnot_G_w : ∀ z : V, ¬ G.Adj w z := fun z h => hw_not (hS h).1
  have hcap_nbr_w : ∀ z : V, (G ⊔ triangleCap u v w).Adj w z ↔ z = u ∨ z = v := fun z => by
    constructor
    · rintro (h | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
      · exact (hnot_G_w z h).elim
      · exact (huw h1.symm).elim
      · exact Or.inl h2
      · exact (hvw h1.symm).elim
      · exact Or.inr h2
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl ⟨huw, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨hvw, Or.inr ⟨rfl, rfl⟩⟩)
  have hside_uw : IsSide (G ⊔ triangleCap u v w) u w := by
    refine ⟨Or.inr (Or.inl (singleEdgeGraph_self_adj huw)), fun z1 z2 ha1 hb1 ha2 hb2 => ?_⟩
    have hz1 := (hcap_nbr_w z1).mp hb1
    have hz2 := (hcap_nbr_w z2).mp hb2
    have h1 : z1 = v := hz1.resolve_left (fun h => (G ⊔ triangleCap u v w).loopless.irrefl u (h ▸ ha1))
    have h2 : z2 = v := hz2.resolve_left (fun h => (G ⊔ triangleCap u v w).loopless.irrefl u (h ▸ ha2))
    exact h1.trans h2.symm
  have hside_vw : IsSide (G ⊔ triangleCap u v w) v w := by
    refine ⟨Or.inr (Or.inr (singleEdgeGraph_self_adj hvw)), fun z1 z2 ha1 hb1 ha2 hb2 => ?_⟩
    have hz1 := (hcap_nbr_w z1).mp hb1
    have hz2 := (hcap_nbr_w z2).mp hb2
    have h1 : z1 = u := hz1.resolve_right (fun h => (G ⊔ triangleCap u v w).loopless.irrefl v (h ▸ ha1))
    have h2 : z2 = u := hz2.resolve_right (fun h => (G ⊔ triangleCap u v w).loopless.irrefl v (h ▸ ha2))
    exact h1.trans h2.symm
  have hcn_old : ∀ x y : V, G.Adj x y → ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
      ∀ z : V, (G ⊔ triangleCap u v w).Adj x z → (G ⊔ triangleCap u v w).Adj y z → G.Adj x z ∧ G.Adj y z := by
    intro x y hxy hne z hxz hyz
    have hcap_z : ∀ a : V, a ∈ S → (triangleCap u v w).Adj a z → z = w ∧ (a = u ∨ a = v) := by
      intro a ha h
      rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
      · exact ⟨h2, Or.inl h1⟩
      · exact (hw_not (h1 ▸ ha)).elim
      · exact ⟨h2, Or.inr h1⟩
      · exact (hw_not (h1 ▸ ha)).elim
    rcases hxz with h1 | h1 <;> rcases hyz with h2 | h2
    · exact ⟨h1, h2⟩
    · have ⟨hzw, _⟩ := hcap_z y (hS hxy).2 h2
      rw [hzw] at h1
      exact (hnot_G_w x ((G.adj_comm _ _).mp h1)).elim
    · have ⟨hzw, _⟩ := hcap_z x (hS hxy).1 h1
      rw [hzw] at h2
      exact (hnot_G_w y ((G.adj_comm _ _).mp h2)).elim
    · have ⟨_, hxu⟩ := hcap_z x (hS hxy).1 h1
      have ⟨_, hyu⟩ := hcap_z y (hS hxy).2 h2
      exfalso
      rcases hxu with hx_u | hx_v <;> rcases hyu with hy_u | hy_v
      · rw [hx_u, hy_u] at hxy; exact G.loopless.irrefl u hxy
      · exact hne (Or.inl ⟨hx_u, hy_v⟩)
      · exact hne (Or.inr ⟨hx_v, hy_u⟩)
      · rw [hx_v, hy_v] at hxy; exact G.loopless.irrefl v hxy
  have hside_old : ∀ x y : V, IsSide G x y → ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
      IsSide (G ⊔ triangleCap u v w) x y := fun x y hs hne =>
    ⟨Or.inl hs.1, fun z1 z2 a1 b1 a2 b2 => by
      have ⟨p1, q1⟩ := hcn_old x y hs.1 hne z1 a1 b1
      have ⟨p2, q2⟩ := hcn_old x y hs.1 hne z2 a2 b2
      exact hs.2 z1 z2 p1 q1 p2 q2⟩
  have hbr_old : ∀ x y : V, IsCOGBridge G x y → ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
      IsCOGBridge (G ⊔ triangleCap u v w) x y := fun x y hb hne =>
    ⟨Or.inl hb.1, fun z ⟨a, b⟩ => hb.2 z (hcn_old x y hb.1 hne z a b)⟩
  have hside_uv : IsCOGBridge G u v → IsSide (G ⊔ triangleCap u v w) u v := fun hbr => by
    refine ⟨Or.inl hbr.1, fun z1 z2 a1 b1 a2 b2 => ?_⟩
    have hzw : ∀ z : V, (G ⊔ triangleCap u v w).Adj u z → (G ⊔ triangleCap u v w).Adj v z → z = w := by
      intro z hau hbv
      rcases hau with ha1 | ha2 <;> rcases hbv with hb1 | hb2
      · exact (hbr.2 z ⟨ha1, hb1⟩).elim
      · rcases hb2 with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
        · exact (huv h1.symm).elim
        · exact (hw_not (h1 ▸ hvS)).elim
        · exact h2
        · exact (hw_not (h1 ▸ hvS)).elim
      · rcases ha2 with ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact h2
        · exact (hw_not (h1 ▸ huS)).elim
        · exact (huv h1).elim
        · exact (hw_not (h1 ▸ huS)).elim
      · rcases ha2 with ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact h2
        · exact (hw_not (h1 ▸ huS)).elim
        · exact (huv h1).elim
        · exact (hw_not (h1 ▸ huS)).elim
    exact (hzw z1 a1 b1).trans (hzw z2 a2 b2).symm
  exact ⟨hcog, hside_uw, hside_vw, hside_old, hbr_old, hside_uv⟩

/-- Attaching a fresh pendant vertex `w ∉ S` to `u ∈ S` via a single edge `{u, w}`. -/
lemma IsCOG.attachPendantEdge [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Set V} {u w : V}
    (hG : IsCOG G) (hS : SupportedOn G S) (hu : u ∈ S) (hw_not : w ∉ S) :
    IsCOG (G ⊔ singleEdgeGraph u w) ∧
    IsCOGBridge (G ⊔ singleEdgeGraph u w) u w ∧
    (∀ x y : V, IsSide G x y → IsSide (G ⊔ singleEdgeGraph u w) x y) ∧
    (∀ x y : V, IsCOGBridge G x y → IsCOGBridge (G ⊔ singleEdgeGraph u w) x y) := by
  have huw : u ≠ w := fun h => hw_not (h ▸ hu)
  have hinter : S ∩ ({u, w} : Set V) = {u} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzS, rfl | rfl⟩
      · rfl
      · exact (hw_not hzS).elim
    · rintro rfl; exact ⟨hu, Or.inl rfl⟩
  have hsupp_e : SupportedOn (singleEdgeGraph u w) ({u, w} : Set V) :=
    singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl)
  exact
    ⟨hG.oneSum (singleEdge_isCOG huw) hS hsupp_e hinter.subset,
     (singleEdge_isCOGBridge huw).oneSum_right hS hsupp_e hinter,
     fun x y hs => hs.oneSum_left hS hsupp_e hinter,
     fun x y hb => hb.oneSum_left hS hsupp_e hinter⟩

end AttachTriangleHelpers

end

end OuterplanarPartition
