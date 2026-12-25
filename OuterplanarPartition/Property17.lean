import OuterplanarPartition.Properties13_14

/-!
# Gonçalves's Property 17 (Arbitrary Planar Triangulations via Separating 3-Cycle Decomposition)

This module proves Gonçalves's Property 17 for every finite `PlanarTriangulation V`:
every planar triangulation `T` with distinguished outer face `(outerA, outerB, outerC)` admits
an extendable stellation `(A, B)` of `T*` such that:
- `A` and `B` are chordal outerplanar graphs (`IsCOG`),
- `A` is connected on `V(T*)`,
- `B` has two connected components on `V(T*)`, separating `outerB` and `outerC`,
- `outerA - outerB` is a side of `A`,
- `outerB - outerC` is a bridge of `A`,
- `outerC - outerA` is a bridge of `B`.

The proof proceeds by strong induction on `T.numEdges`:
1. If `T` has no separating 3-cycle, `T.toWTriangulation` is a `WTriangulation` with
   3-boundary `([outerA, outerB], [outerB, outerC], [outerC, outerA])`, so `property_13`
   immediately yields the invariant.
2. If `T` has a separating 3-cycle `(x, y, z)`, we split `T` into `T_ext` and `T_int` via
   `T.splitSeparatingTriangle`, apply IH to `T_ext`, read the extendable triangle `(a', b', c')`
   of the f-vertex `v = fVert sepTri`, reorient `T_int` to outer face `(a', b', c')`, apply IH
   to `T_int'`, delete `v` from `(A_e, B_e)`, drop the two bridge edges `{b'c', c'a'}` from
   `(A_i, B_i)` (keeping `a'b'`, following `src/opd/goncalves.py` rather than the preprint typo),
   and glue the pieces using `twoSum_side` and `oneSum`.
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact invariant of Gonçalves's Property 17 on a `PlanarTriangulation V`. -/
structure Property17Inv (T : PlanarTriangulation V)
    (A B : SimpleGraph (StellVert V)) : Prop where
  hext : ExtendableStellation T.G T.verts T.innerFaces A B
  hA_cog : IsCOG A
  hB_cog : IsCOG B
  hA_conn : ConnectedOn A (stellVerts T.verts T.innerFaces : Set (StellVert V))
  hB_2comp : HasTwoCompsSep B (stellVerts T.verts T.innerFaces : Set (StellVert V))
    (origVert T.outerB) (origVert T.outerC)
  hab_side : IsSide A (origVert T.outerA) (origVert T.outerB)
  hbc_bridge : IsCOGBridge A (origVert T.outerB) (origVert T.outerC)
  hca_bridge : IsCOGBridge B (origVert T.outerC) (origVert T.outerA)

/-! ### Helper A: Deleting a Simplicial Vertex (Degree 1 or Degree 2 Triangle Cap) -/

private lemma reachable_deleteVert_of_nbrs_clique {α : Type*} {G : SimpleGraph α} {v : α}
    (hclique : ∀ x y : α, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y)
    {a b : α} (ha : a ≠ v) (hb : b ≠ v) :
    (deleteVert G v).Reachable a b ↔ G.Reachable a b := by
  constructor
  · exact reachable_mono (deleteVert_le G v)
  · rintro ⟨p⟩
    suffices ∀ n : ℕ, ∀ {x : α} (q : G.Walk x b), q.length ≤ n → x ≠ v →
        (deleteVert G v).Reachable x b from this p.length p le_rfl ha
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x q hlen hx
      cases q with
      | nil => exact Reachable.rfl
      | @cons _ c _ hxc q' =>
        by_cases hcv : c = v
        · cases hcv
          cases q' with
          | nil => exact (hb rfl).elim
          | @cons _ d _ hvd q'' =>
            have hdv : d ≠ v := (G.ne_of_adj hvd).symm
            have hlen'' : q''.length < n := by simp only [Walk.length_cons] at hlen; omega
            by_cases hxd : x = d
            · subst hxd
              exact ih q''.length hlen'' q'' le_rfl hx
            · have hxd_adj : G.Adj x d := hclique x d hxc.symm hvd hxd
              have hstep : (deleteVert G v).Adj x d := ⟨hxd_adj, hx, hdv⟩
              exact hstep.reachable.trans (ih q''.length hlen'' q'' le_rfl hdv)
        · have hstep : (deleteVert G v).Adj x c := ⟨hxc, hx, hcv⟩
          have hlen' : q'.length < n := by simp only [Walk.length_cons] at hlen; omega
          exact hstep.reachable.trans (ih q'.length hlen' q' le_rfl hcv)

private lemma supportedOn_deleteVert {α : Type*} {G : SimpleGraph α} {S : Set α} {v : α}
    (hS : SupportedOn G S) : SupportedOn (deleteVert G v) (S \ {v}) := fun _ _ h =>
  ⟨⟨(hS h.1).1, h.2.1⟩, ⟨(hS h.1).2, h.2.2⟩⟩

private lemma connectedOn_deleteVert_of_nbrs_clique {α : Type*} {G : SimpleGraph α} {S : Set α}
    {v : α} (hconn : ConnectedOn G S) (hne : (S \ {v}).Nonempty)
    (hclique : ∀ x y : α, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y) :
    ConnectedOn (deleteVert G v) (S \ {v}) := by
  refine ⟨hne, fun a ha b hb => ?_⟩
  exact (reachable_deleteVert_of_nbrs_clique hclique ha.2 hb.2).mpr (hconn.2 a ha.1 b hb.1)

private lemma hasTwoCompsSep_deleteVert_of_nbrs_clique {α : Type*} {G : SimpleGraph α}
    {S : Set α} {v b1 bq : α} (h2c : HasTwoCompsSep G S b1 bq)
    (hb1 : b1 ≠ v) (hbq : bq ≠ v)
    (hclique : ∀ x y : α, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y) :
    HasTwoCompsSep (deleteVert G v) (S \ {v}) b1 bq := by
  refine ⟨⟨h2c.1, hb1⟩, ⟨h2c.2.1, hbq⟩, ?_, ?_⟩
  · intro hr; exact h2c.2.2.1 (reachable_mono (deleteVert_le G v) hr)
  · intro z hz
    rcases h2c.2.2.2 z hz.1 with h1 | h2
    · exact Or.inl ((reachable_deleteVert_of_nbrs_clique hclique hz.2 hb1).mpr h1)
    · exact Or.inr ((reachable_deleteVert_of_nbrs_clique hclique hz.2 hbq).mpr h2)

private lemma isSide_deleteVert {α : Type*} {G : SimpleGraph α} {v a b : α}
    (hs : IsSide G a b) (ha : a ≠ v) (hb : b ≠ v) : IsSide (deleteVert G v) a b :=
  ⟨⟨hs.1, ha, hb⟩, fun w1 w2 h1a h1b h2a h2b => hs.2 w1 w2 h1a.1 h1b.1 h2a.1 h2b.1⟩

private lemma isCOGBridge_deleteVert {α : Type*} {G : SimpleGraph α} {v a b : α}
    (hbr : IsCOGBridge G a b) (ha : a ≠ v) (hb : b ≠ v) : IsCOGBridge (deleteVert G v) a b :=
  ⟨⟨hbr.1, ha, hb⟩, fun w ⟨hwa, hwb⟩ => hbr.2 w ⟨hwa.1, hwb.1⟩⟩

private lemma isCOGBridge_deleteVert_of_isSide_common {α : Type*} {G : SimpleGraph α} {v a b : α}
    (hs : IsSide G a b) (hva : G.Adj v a) (hvb : G.Adj v b) :
    IsCOGBridge (deleteVert G v) a b :=
  ⟨⟨hs.1, (G.ne_of_adj hva).symm, (G.ne_of_adj hvb).symm⟩, fun w ⟨hwa, hwb⟩ =>
    hwa.2.2 (hs.2 w v hwa.1 hwb.1 hva.symm hvb.symm)⟩

private lemma common_neighbor_twoSum_left_of_ne {α : Type*} {G1 G2 : SimpleGraph α}
    {S1 S2 : Set α} {u v : α}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) {x y : α} (hxy : G1.Adj x y) (hne : s(x, y) ≠ s(u, v)) (w : α) :
    ((G1 ⊔ G2).Adj x w ∧ (G1 ⊔ G2).Adj y w) ↔ (G1.Adj x w ∧ G1.Adj y w) := by
  have hmem_uv : ∀ z : α, z ∈ S1 → z ∈ S2 → z = u ∨ z = v := fun z hz1 hz2 => by
    have h : z ∈ ({u, v} : Set α) := hinter ▸ ⟨hz1, hz2⟩; exact h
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

private lemma isSide_twoSum_left_of_ne {α : Type*} {G1 G2 : SimpleGraph α}
    {S1 S2 : Set α} {u v : α}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) {x y : α} (hside : IsSide G1 x y) (hne : s(x, y) ≠ s(u, v)) :
    IsSide (G1 ⊔ G2) x y :=
  ⟨Or.inl hside.1, fun w1 w2 a1 b1 a2 b2 =>
    let ⟨p1, q1⟩ := (common_neighbor_twoSum_left_of_ne h1 h2 hinter huv1 hside.1 hne w1).mp ⟨a1, b1⟩
    let ⟨p2, q2⟩ := (common_neighbor_twoSum_left_of_ne h1 h2 hinter huv1 hside.1 hne w2).mp ⟨a2, b2⟩
    hside.2 w1 w2 p1 q1 p2 q2⟩

private lemma isCOGBridge_twoSum_left_of_ne {α : Type*} {G1 G2 : SimpleGraph α}
    {S1 S2 : Set α} {u v : α}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 = {u, v})
    (huv1 : G1.Adj u v) {x y : α} (hbr : IsCOGBridge G1 x y) (hne : s(x, y) ≠ s(u, v)) :
    IsCOGBridge (G1 ⊔ G2) x y :=
  ⟨Or.inl hbr.1, fun w ⟨a1, b1⟩ =>
    hbr.2 w ((common_neighbor_twoSum_left_of_ne h1 h2 hinter huv1 hbr.1 hne w).mp ⟨a1, b1⟩)⟩

/-! ### Helper B: Deleting a Bridge Splits a Connected COG into Two Connected COGs -/

private lemma deleteEdge_bridge_walk_split {α : Type*} {G : SimpleGraph α} {u v : α}
    {a b : α} (p : G.Walk a b) :
    (G.deleteEdges {s(u, v)}).Reachable a b ∨
    ((G.deleteEdges {s(u, v)}).Reachable a u ∧ (G.deleteEdges {s(u, v)}).Reachable v b) ∨
    ((G.deleteEdges {s(u, v)}).Reachable a v ∧ (G.deleteEdges {s(u, v)}).Reachable u b) := by
  induction p with
  | nil => exact Or.inl Reachable.rfl
  | @cons x y z hxy q ih =>
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; rw [h2] at ih
        rcases ih with h | ⟨_, h2'⟩ | ⟨_, h2'⟩
        · exact Or.inr (Or.inl ⟨Reachable.rfl, h⟩)
        · exact Or.inr (Or.inl ⟨Reachable.rfl, h2'⟩)
        · exact Or.inl h2'
      · rw [h1]; rw [h2] at ih
        rcases ih with h | ⟨_, h2'⟩ | ⟨_, h2'⟩
        · exact Or.inr (Or.inr ⟨Reachable.rfl, h⟩)
        · exact Or.inl h2'
        · exact Or.inr (Or.inr ⟨Reachable.rfl, h2'⟩)
    · have hstep : (G.deleteEdges {s(u, v)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hstep.reachable.trans h)
      · exact Or.inr (Or.inl ⟨hstep.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hstep.reachable.trans h1, h2⟩)

private lemma glue_deleteBridge_twoComp {α : Type*} [Fintype α] [DecidableEq α]
    {H G : SimpleGraph α} {SH SG : Set α} {a' b' c' : α}
    (hH_cog : IsCOG H) (hG_cog : IsCOG G)
    (hSH : SupportedOn H SH) (hSG : SupportedOn G SG)
    (hG_conn : ConnectedOn G SG)
    (hinter : SH ∩ SG = {a', b', c'})
    (hab_H : IsSide H a' b') (hab_G : IsSide G a' b')
    (hbc_G : IsCOGBridge G b' c')
    (hab_ne : a' ≠ b') (hac_ne : a' ≠ c') (hbc_ne : b' ≠ c') :
    let G' := G.deleteEdges {s(b', c')}
    IsCOG (H ⊔ G') ∧
    (ConnectedOn H SH → ConnectedOn (H ⊔ G') (SH ∪ SG)) ∧
    (∀ u v : α, HasTwoCompsSep H SH u v → HasTwoCompsSep (H ⊔ G') (SH ∪ SG) u v) ∧
    (∀ x y : α, IsSide H x y → s(x, y) ≠ s(a', b') → IsSide (H ⊔ G') x y) ∧
    (IsCOGBridge H a' b' → IsSide (H ⊔ G') a' b') ∧
    (∀ x y : α, IsCOGBridge H x y → s(x, y) ≠ s(a', b') → IsCOGBridge (H ⊔ G') x y) := by
  classical
  let G' := G.deleteEdges {s(b', c')}
  have hG'_le : G' ≤ G := deleteEdges_le _
  have hG'_supp : SupportedOn G' SG := fun x y h => hSG (hG'_le h)
  have hbc_br : G.IsBridge s(b', c') := (hG_cog.2.isCOGBridge_iff_isBridge.mp hbc_G).2
  have hG'_cog : IsCOG G' :=
    hG_cog.deleteEdges_of_bridges {s(b', c')} (fun e he => by
      rw [Set.mem_singleton_iff] at he; rwa [he])
  have hbc_not_reach : ¬ G'.Reachable b' c' := SimpleGraph.isBridge_iff.mp hbc_br
  have ha'_SG : a' ∈ SG := (hinter.symm ▸ Set.mem_insert _ _).2
  have hb'_SG : b' ∈ SG := (hinter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)).2
  have hc'_SG : c' ∈ SG := (hinter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)).2
  have ha'_SH : a' ∈ SH := (hinter.symm ▸ Set.mem_insert _ _).1
  have hb'_SH : b' ∈ SH := (hinter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)).1
  have hc'_SH : c' ∈ SH := (hinter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)).1
  have hab_G' : G'.Adj a' b' := deleteEdges_adj.mpr ⟨hab_G.1, fun heq => by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab_ne h1
    · exact hac_ne h1⟩
  let Cab : Set α := {z ∈ SG | G'.Reachable b' z}
  let Cc : Set α := {z ∈ SG | G'.Reachable c' z}
  have hb'_Cab : b' ∈ Cab := ⟨hb'_SG, Reachable.rfl⟩
  have ha'_Cab : a' ∈ Cab := ⟨ha'_SG, hab_G'.symm.reachable⟩
  have hc'_Cc : c' ∈ Cc := ⟨hc'_SG, Reachable.rfl⟩
  have hdisj_C : Disjoint Cab Cc := Set.disjoint_left.mpr fun z hz1 hz2 =>
    hbc_not_reach (hz1.2.trans hz2.2.symm)
  have hunion_C : Cab ∪ Cc = SG := by
    ext z; constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      obtain ⟨p⟩ := hG_conn.2 b' hb'_SG z hz
      rcases deleteEdge_bridge_walk_split (u := b') (v := c') p with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h2⟩
      · exact (hbc_not_reach h1).elim
  let Gab := restrictSet G' Cab
  let Gc := restrictSet G' Cc
  have hG'_eq : G' = Gab ⊔ Gc := by
    ext x y; constructor
    · intro hxy
      have hx := (hG'_supp hxy).1
      rw [← hunion_C] at hx
      rcases hx with hx | hx
      · exact Or.inl ⟨hxy, hx, (hG'_supp hxy).2, hx.2.trans hxy.reachable⟩
      · exact Or.inr ⟨hxy, hx, (hG'_supp hxy).2, hx.2.trans hxy.reachable⟩
    · rintro (h | h) <;> exact h.1
  have hGab_cog : IsCOG Gab := hG'_cog.restrictSet_isCOG Cab
  have hGc_cog : IsCOG Gc := hG'_cog.restrictSet_isCOG Cc
  have hGab_supp : SupportedOn Gab Cab := restrictSet_supportedOn G' Cab
  have hGc_supp : SupportedOn Gc Cc := restrictSet_supportedOn G' Cc
  have hGab_conn : ConnectedOn Gab Cab := by
    have hr : ∀ z ∈ Cab, Gab.Reachable b' z := fun z hz => by
      obtain ⟨p⟩ := hz.2
      have hsub : ∀ {x y : α} (q : G'.Walk x y), x ∈ Cab → Gab.Reachable x y := fun q => by
        induction q with
        | nil => intro _; exact Reachable.rfl
        | cons h12 _ ih =>
          intro hx1
          have hx2 : _ ∈ Cab := ⟨(hG'_supp h12).2, hx1.2.trans h12.reachable⟩
          exact (show Gab.Adj _ _ from ⟨h12, hx1, hx2⟩).reachable.trans (ih hx2)
      exact hsub p hb'_Cab
    exact ⟨⟨b', hb'_Cab⟩, fun x hx y hy => (hr x hx).symm.trans (hr y hy)⟩
  have hGc_conn : ConnectedOn Gc Cc := by
    have hr : ∀ z ∈ Cc, Gc.Reachable c' z := fun z hz => by
      obtain ⟨p⟩ := hz.2
      have hsub : ∀ {x y : α} (q : G'.Walk x y), x ∈ Cc → Gc.Reachable x y := fun q => by
        induction q with
        | nil => intro _; exact Reachable.rfl
        | cons h12 _ ih =>
          intro hx1
          have hx2 : _ ∈ Cc := ⟨(hG'_supp h12).2, hx1.2.trans h12.reachable⟩
          exact (show Gc.Adj _ _ from ⟨h12, hx1, hx2⟩).reachable.trans (ih hx2)
      exact hsub p hc'_Cc
    exact ⟨⟨c', hc'_Cc⟩, fun x hx y hy => (hr x hx).symm.trans (hr y hy)⟩
  have hSH_inter_Cab : SH ∩ Cab = {a', b'} := by
    ext z; constructor
    · rintro ⟨hzH, hzCab⟩
      have hz_in : z ∈ SH ∩ SG := ⟨hzH, hzCab.1⟩
      rw [hinter] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (Set.disjoint_left.mp hdisj_C hzCab hc'_Cc).elim
    · rintro (rfl | rfl)
      · exact ⟨ha'_SH, ha'_Cab⟩
      · exact ⟨hb'_SH, hb'_Cab⟩
  have hCab_inter_Cc : (SH ∪ Cab) ∩ Cc = {c'} := by
    ext z; constructor
    · rintro ⟨hzH | hzCab, hzCc⟩
      · have hz_in : z ∈ SH ∩ SG := ⟨hzH, hzCc.1⟩
        rw [hinter] at hz_in
        rcases hz_in with rfl | rfl | rfl
        · exact (Set.disjoint_left.mp hdisj_C ha'_Cab hzCc).elim
        · exact (Set.disjoint_left.mp hdisj_C hb'_Cab hzCc).elim
        · rfl
      · exact (Set.disjoint_left.mp hdisj_C hzCab hzCc).elim
    · rintro rfl; exact ⟨Or.inl hc'_SH, hc'_Cc⟩
  have hGab_side : IsSide Gab a' b' :=
    ⟨⟨hab_G', ha'_Cab, hb'_Cab⟩, fun w1 w2 h1a h1b h2a h2b =>
      hab_G.2 w1 w2 (hG'_le h1a.1) (hG'_le h1b.1) (hG'_le h2a.1) (hG'_le h2b.1)⟩
  have hM_cog : IsCOG (H ⊔ Gab) :=
    hH_cog.twoSum_side hGab_cog hSH hGab_supp hSH_inter_Cab.subset hab_H hGab_side
  have hM_supp : SupportedOn (H ⊔ Gab) (SH ∪ Cab) := fun x y h => by
    rcases h with h | h
    · exact ⟨Or.inl (hSH h).1, Or.inl (hSH h).2⟩
    · exact ⟨Or.inr (hGab_supp h).1, Or.inr (hGab_supp h).2⟩
  have hall_eq : H ⊔ G' = (H ⊔ Gab) ⊔ Gc := by rw [hG'_eq, sup_assoc]
  have hS_eq : SH ∪ SG = (SH ∪ Cab) ∪ Cc := by rw [← hunion_C, Set.union_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hall_eq]
    exact hM_cog.oneSum hGc_cog hM_supp hGc_supp hCab_inter_Cc.subset
  · intro hH_conn
    rw [hall_eq, hS_eq]
    have hM_conn : ConnectedOn (H ⊔ Gab) (SH ∪ Cab) :=
      ConnectedOn.of_sup_overlap hH_conn hGab_conn ha'_SH ha'_Cab
    exact ConnectedOn.of_sup_overlap hM_conn hGc_conn (Or.inl hc'_SH) hc'_Cc
  · intro u v h2c
    rw [hall_eq, hS_eq]
    have hM_2c : HasTwoCompsSep (H ⊔ Gab) (SH ∪ Cab) u v :=
      h2c.twoSum_left hSH hGab_supp hSH_inter_Cab hab_H.1 hGab_conn
    exact hM_2c.oneSum_left hM_supp hGc_supp hCab_inter_Cc hGc_conn
  · intro x y hs hne
    rw [hall_eq]
    have hsM : IsSide (H ⊔ Gab) x y :=
      isSide_twoSum_left_of_ne hSH hGab_supp hSH_inter_Cab hab_H.1 hs hne
    exact hsM.oneSum_left hM_supp hGc_supp hCab_inter_Cc
  · intro hbrH
    rw [hall_eq]
    have hsM : IsSide (H ⊔ Gab) a' b' := by
      refine ⟨Or.inl hbrH.1, fun w1 w2 h1a h1b h2a h2b => ?_⟩
      have hw : ∀ w, (H ⊔ Gab).Adj a' w → (H ⊔ Gab).Adj b' w → Gab.Adj a' w ∧ Gab.Adj b' w := by
        intro w hwa hwb
        rcases hwa with hwaH | hwaG <;> rcases hwb with hwbH | hwbG
        · exact (hbrH.2 w ⟨hwaH, hwbH⟩).elim
        · have hw_in : w ∈ SH ∩ Cab := ⟨(hSH hwaH).2, (hGab_supp hwbG).2⟩
          rw [hSH_inter_Cab] at hw_in
          rcases hw_in with rfl | rfl
          · exact (H.loopless.irrefl _ hwaH).elim
          · exact (Gab.loopless.irrefl _ hwbG).elim
        · have hw_in : w ∈ SH ∩ Cab := ⟨(hSH hwbH).2, (hGab_supp hwaG).2⟩
          rw [hSH_inter_Cab] at hw_in
          rcases hw_in with rfl | rfl
          · exact (Gab.loopless.irrefl _ hwaG).elim
          · exact (H.loopless.irrefl _ hwbH).elim
        · exact ⟨hwaG, hwbG⟩
      have h1 := hw w1 h1a h1b; have h2 := hw w2 h2a h2b
      exact hGab_side.2 w1 w2 h1.1 h1.2 h2.1 h2.2
    exact hsM.oneSum_left hM_supp hGc_supp hCab_inter_Cc
  · intro x y hbr hne
    rw [hall_eq]
    have hbrM : IsCOGBridge (H ⊔ Gab) x y :=
      isCOGBridge_twoSum_left_of_ne hSH hGab_supp hSH_inter_Cab hab_H.1 hbr hne
    exact hbrM.oneSum_left hM_supp hGc_supp hCab_inter_Cc

/-! ### Helper C: Deleting a Bridge Splits a 2-Component COG into Three Disjoint Components (3 × 1-Sum) -/

private lemma glue_deleteBridge_threeComp {α : Type*} [Fintype α] [DecidableEq α]
    {H G : SimpleGraph α} {SH SG : Set α} {a' b' c' : α}
    (hH_cog : IsCOG H) (hG_cog : IsCOG G)
    (hSH : SupportedOn H SH) (hSG : SupportedOn G SG)
    (hG_2c : HasTwoCompsSep G SG b' c')
    (hinter : SH ∩ SG = {a', b', c'})
    (hca_G : IsCOGBridge G c' a') :
    let G' := G.deleteEdges {s(c', a')}
    IsCOG (H ⊔ G') ∧
    (ConnectedOn H SH → ConnectedOn (H ⊔ G') (SH ∪ SG)) ∧
    (∀ u v : α, HasTwoCompsSep H SH u v → HasTwoCompsSep (H ⊔ G') (SH ∪ SG) u v) ∧
    (∀ x y : α, IsSide H x y → IsSide (H ⊔ G') x y) ∧
    (∀ x y : α, IsCOGBridge H x y → IsCOGBridge (H ⊔ G') x y) := by
  classical
  let G' := G.deleteEdges {s(c', a')}
  have hG'_le : G' ≤ G := deleteEdges_le _
  have hG'_supp : SupportedOn G' SG := fun x y h => hSG (hG'_le h)
  have hca_br : G.IsBridge s(c', a') := (hG_cog.2.isCOGBridge_iff_isBridge.mp hca_G).2
  have hG'_cog : IsCOG G' :=
    hG_cog.deleteEdges_of_bridges {s(c', a')} (fun e he => by
      rw [Set.mem_singleton_iff] at he; rwa [he])
  have hca_not_reach : ¬ G'.Reachable c' a' := SimpleGraph.isBridge_iff.mp hca_br
  have hbc_not_reach_G : ¬ G.Reachable b' c' := hG_2c.2.2.1
  have hba_not_reach_G : ¬ G.Reachable b' a' := fun h =>
    hbc_not_reach_G (h.trans hca_G.1.symm.reachable)
  have hbc_not_reach : ¬ G'.Reachable b' c' := fun h => hbc_not_reach_G (reachable_mono hG'_le h)
  have hba_not_reach : ¬ G'.Reachable b' a' := fun h => hba_not_reach_G (reachable_mono hG'_le h)
  have ha'_SG : a' ∈ SG := (hinter.symm ▸ Set.mem_insert _ _).2
  have hb'_SG : b' ∈ SG := (hinter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)).2
  have hc'_SG : c' ∈ SG := (hinter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)).2
  have ha'_SH : a' ∈ SH := (hinter.symm ▸ Set.mem_insert _ _).1
  have hb'_SH : b' ∈ SH := (hinter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)).1
  have hc'_SH : c' ∈ SH := (hinter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)).1
  let Cb : Set α := {z ∈ SG | G'.Reachable b' z}
  let Cc : Set α := {z ∈ SG | G'.Reachable c' z}
  let Ca : Set α := {z ∈ SG | G'.Reachable a' z}
  have hb'_Cb : b' ∈ Cb := ⟨hb'_SG, Reachable.rfl⟩
  have hc'_Cc : c' ∈ Cc := ⟨hc'_SG, Reachable.rfl⟩
  have ha'_Ca : a' ∈ Ca := ⟨ha'_SG, Reachable.rfl⟩
  have hdisj_bc : Disjoint Cb Cc := Set.disjoint_left.mpr fun z h1 h2 => hbc_not_reach (h1.2.trans h2.2.symm)
  have hdisj_ba : Disjoint Cb Ca := Set.disjoint_left.mpr fun z h1 h2 => hba_not_reach (h1.2.trans h2.2.symm)
  have hdisj_ca : Disjoint Cc Ca := Set.disjoint_left.mpr fun z h1 h2 => hca_not_reach (h1.2.trans h2.2.symm)
  have hunion_C : (Cb ∪ Cc) ∪ Ca = SG := by
    ext z; constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hz
      rcases hG_2c.2.2.2 z hz with hzb | hzc
      · obtain ⟨p⟩ := hzb.symm
        rcases deleteEdge_bridge_walk_split (u := c') (v := a') p with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (Or.inl ⟨hz, h⟩)
        · exact (hbc_not_reach_G (reachable_mono hG'_le h1)).elim
        · exact (hba_not_reach_G (reachable_mono hG'_le h1)).elim
      · obtain ⟨p⟩ := hzc.symm
        rcases deleteEdge_bridge_walk_split (u := c') (v := a') p with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl (Or.inr ⟨hz, h⟩)
        · exact Or.inr ⟨hz, h2⟩
        · exact (hca_not_reach h1).elim
  let Gb := restrictSet G' Cb
  let Gc := restrictSet G' Cc
  let Ga := restrictSet G' Ca
  have hG'_eq : G' = (Gb ⊔ Gc) ⊔ Ga := by
    ext x y; constructor
    · intro hxy
      have hx := (hG'_supp hxy).1
      rw [← hunion_C] at hx
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl ⟨hxy, hx, (hG'_supp hxy).2, hx.2.trans hxy.reachable⟩)
      · exact Or.inl (Or.inr ⟨hxy, hx, (hG'_supp hxy).2, hx.2.trans hxy.reachable⟩)
      · exact Or.inr ⟨hxy, hx, (hG'_supp hxy).2, hx.2.trans hxy.reachable⟩
    · rintro ((h | h) | h) <;> exact h.1
  have hGb_cog : IsCOG Gb := hG'_cog.restrictSet_isCOG Cb
  have hGc_cog : IsCOG Gc := hG'_cog.restrictSet_isCOG Cc
  have hGa_cog : IsCOG Ga := hG'_cog.restrictSet_isCOG Ca
  have hGb_supp : SupportedOn Gb Cb := restrictSet_supportedOn G' Cb
  have hGc_supp : SupportedOn Gc Cc := restrictSet_supportedOn G' Cc
  have hGa_supp : SupportedOn Ga Ca := restrictSet_supportedOn G' Ca
  have mk_conn : ∀ (r : α), r ∈ SG →
      ConnectedOn (restrictSet G' {z ∈ SG | G'.Reachable r z}) {z ∈ SG | G'.Reachable r z} := by
    intro r hrSG
    let C : Set α := {z ∈ SG | G'.Reachable r z}
    have hrC : r ∈ C := ⟨hrSG, Reachable.rfl⟩
    have hr : ∀ z ∈ C, (restrictSet G' C).Reachable r z := fun z hz => by
      obtain ⟨p⟩ := hz.2
      have hsub : ∀ {x y : α} (q : G'.Walk x y), x ∈ C → (restrictSet G' C).Reachable x y := fun q => by
        induction q with
        | nil => intro _; exact Reachable.rfl
        | cons h12 _ ih =>
          intro hx1
          have hx2 : _ ∈ C := ⟨(hG'_supp h12).2, hx1.2.trans h12.reachable⟩
          exact (show (restrictSet G' C).Adj _ _ from ⟨h12, hx1, hx2⟩).reachable.trans (ih hx2)
      exact hsub p hrC
    exact ⟨⟨r, hrC⟩, fun x hx y hy => (hr x hx).symm.trans (hr y hy)⟩
  have hGb_conn : ConnectedOn Gb Cb := mk_conn b' hb'_SG
  have hGc_conn : ConnectedOn Gc Cc := mk_conn c' hc'_SG
  have hGa_conn : ConnectedOn Ga Ca := mk_conn a' ha'_SG
  have hint1 : SH ∩ Cb = {b'} := by
    ext z; constructor
    · rintro ⟨hzH, hzCb⟩
      have hz_in : z ∈ SH ∩ SG := ⟨hzH, hzCb.1⟩
      rw [hinter] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · exact (Set.disjoint_left.mp hdisj_ba hzCb ha'_Ca).elim
      · rfl
      · exact (Set.disjoint_left.mp hdisj_bc hzCb hc'_Cc).elim
    · rintro rfl; exact ⟨hb'_SH, hb'_Cb⟩
  have hint2 : (SH ∪ Cb) ∩ Cc = {c'} := by
    ext z; constructor
    · rintro ⟨hzH | hzCb, hzCc⟩
      · have hz_in : z ∈ SH ∩ SG := ⟨hzH, hzCc.1⟩
        rw [hinter] at hz_in
        rcases hz_in with rfl | rfl | rfl
        · exact (Set.disjoint_left.mp hdisj_ca hzCc ha'_Ca).elim
        · exact (Set.disjoint_left.mp hdisj_bc hb'_Cb hzCc).elim
        · rfl
      · exact (Set.disjoint_left.mp hdisj_bc hzCb hzCc).elim
    · rintro rfl; exact ⟨Or.inl hc'_SH, hc'_Cc⟩
  have hint3 : ((SH ∪ Cb) ∪ Cc) ∩ Ca = {a'} := by
    ext z; constructor
    · rintro ⟨(hzH | hzCb) | hzCc, hzCa⟩
      · have hz_in : z ∈ SH ∩ SG := ⟨hzH, hzCa.1⟩
        rw [hinter] at hz_in
        rcases hz_in with rfl | rfl | rfl
        · rfl
        · exact (Set.disjoint_left.mp hdisj_ba hb'_Cb hzCa).elim
        · exact (Set.disjoint_left.mp hdisj_ca hc'_Cc hzCa).elim
      · exact (Set.disjoint_left.mp hdisj_ba hzCb hzCa).elim
      · exact (Set.disjoint_left.mp hdisj_ca hzCc hzCa).elim
    · rintro rfl; exact ⟨Or.inl (Or.inl ha'_SH), ha'_Ca⟩
  have h1_cog : IsCOG (H ⊔ Gb) := hH_cog.oneSum hGb_cog hSH hGb_supp hint1.subset
  have h1_supp : SupportedOn (H ⊔ Gb) (SH ∪ Cb) := fun x y h => by
    rcases h with h | h
    · exact ⟨Or.inl (hSH h).1, Or.inl (hSH h).2⟩
    · exact ⟨Or.inr (hGb_supp h).1, Or.inr (hGb_supp h).2⟩
  have h2_cog : IsCOG ((H ⊔ Gb) ⊔ Gc) := h1_cog.oneSum hGc_cog h1_supp hGc_supp hint2.subset
  have h2_supp : SupportedOn ((H ⊔ Gb) ⊔ Gc) ((SH ∪ Cb) ∪ Cc) := fun x y h => by
    rcases h with h | h
    · exact ⟨Or.inl (h1_supp h).1, Or.inl (h1_supp h).2⟩
    · exact ⟨Or.inr (hGc_supp h).1, Or.inr (hGc_supp h).2⟩
  have hall_eq : H ⊔ G' = ((H ⊔ Gb) ⊔ Gc) ⊔ Ga := by
    rw [hG'_eq]; ac_rfl
  have hS_eq : SH ∪ SG = ((SH ∪ Cb) ∪ Cc) ∪ Ca := by
    rw [← hunion_C]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hall_eq]; exact h2_cog.oneSum hGa_cog h2_supp hGa_supp hint3.subset
  · intro hH_conn
    rw [hall_eq, hS_eq]
    have hc1 := ConnectedOn.of_sup_overlap hH_conn hGb_conn hb'_SH hb'_Cb
    have hc2 := ConnectedOn.of_sup_overlap hc1 hGc_conn (Or.inl hc'_SH) hc'_Cc
    exact ConnectedOn.of_sup_overlap hc2 hGa_conn (Or.inl (Or.inl ha'_SH)) ha'_Ca
  · intro u v h2c
    rw [hall_eq, hS_eq]
    have h2c1 := h2c.oneSum_left hSH hGb_supp hint1 hGb_conn
    have h2c2 := h2c1.oneSum_left h1_supp hGc_supp hint2 hGc_conn
    exact h2c2.oneSum_left h2_supp hGa_supp hint3 hGa_conn
  · intro x y hs
    rw [hall_eq]
    exact ((hs.oneSum_left hSH hGb_supp hint1).oneSum_left h1_supp hGc_supp hint2).oneSum_left
      h2_supp hGa_supp hint3
  · intro x y hbr
    rw [hall_eq]
    exact ((hbr.oneSum_left hSH hGb_supp hint1).oneSum_left h1_supp hGc_supp hint2).oneSum_left
      h2_supp hGa_supp hint3

/-! ### Base Case: No Separating 3-Cycle -/

private lemma property_17_no_sep3 (T : PlanarTriangulation V)
    (hno_sep : ∀ x y z : V, ¬ T.IsSeparating3Cycle x y z) :
    ∃ A B : SimpleGraph (StellVert V), Property17Inv T A B := by
  let W := T.toWTriangulation hno_sep
  let a_path : List V := [T.outerA, T.outerB]
  let b_path : List V := [T.outerB, T.outerC]
  let c_path : List V := [T.outerC, T.outerA]
  have tb : IsThreeBoundary W a_path b_path c_path :=
    { ha_len := le_rfl
      hb_len := le_rfl
      hc_len := le_rfl
      hab_end := rfl
      hbc_end := rfl
      hca_end := rfl
      houter := rfl
      ha_chordless := fun _ _ hj h => by simp [a_path] at hj; omega
      hb_chordless := fun _ _ hj h => by simp [b_path] at hj; omega
      hc_chordless := fun _ _ hj h => by simp [c_path] at hj; omega }
  obtain ⟨A, B, h13⟩ := property_13 W tb
  have hfaces : W.innerFaces = T.innerFaces := T.toWTriangulation_innerFaces hno_sep
  refine ⟨A, B, ?_⟩
  exact
    { hext := hfaces ▸ h13.hext
      hA_cog := h13.hA_cog
      hB_cog := h13.hB_cog
      hA_conn := hfaces ▸ h13.hA_conn
      hB_2comp := hfaces ▸ h13.hB_2comp
      hab_side := h13.ha12_side
      hbc_bridge := h13.hb_bridges 0 (by simp [b_path])
      hca_bridge := h13.hc_bridges 0 (by simp [c_path]) }

/-! ### Helper D: Combining Extendable Stellations Across a Separating 3-Cycle -/

private lemma extendableStellation_sep3_glue
    {T T_ext T_int : PlanarTriangulation V} {sepTri : Tri V} {a' b' c' : V}
    {Ae Be Ai Bi : SimpleGraph (StellVert V)}
    (hsep_eq : sepTri.1 = {a', b', c'})
    (hab : a' ≠ b') (hac : a' ≠ c') (hbc : b' ≠ c')
    (hsup : T_ext.G ⊔ T_int.G = T.G)
    (hinf : ∀ u v : V, (T_ext.G ⊓ T_int.G).Adj u v ↔
      u ≠ v ∧ u ∈ ({a', b', c'} : Finset V) ∧ v ∈ ({a', b', c'} : Finset V))
    (_hverts_union : T_ext.verts ∪ T_int.verts = T.verts)
    (hsep_mem_ext : sepTri ∈ T_ext.innerFaces)
    (hfaces_disj : Disjoint (T_ext.innerFaces.erase sepTri) T_int.innerFaces)
    (hfaces_union : (T_ext.innerFaces.erase sepTri) ∪ T_int.innerFaces = T.innerFaces)
    (hext_e : ExtendableStellation T_ext.G T_ext.verts T_ext.innerFaces Ae Be)
    (hext_i : ExtendableStellation T_int.G T_int.verts T_int.innerFaces Ai Bi)
    (hAe_ab : Ae.Adj (origVert a') (origVert b'))
    (hAi_ab : Ai.Adj (origVert a') (origVert b'))
    (hAi_bc_br : IsCOGBridge Ai (origVert b') (origVert c'))
    (hBi_ca_br : IsCOGBridge Bi (origVert c') (origVert a')) :
    ExtendableStellation T.G T.verts T.innerFaces
      (deleteVert Ae (fVert sepTri) ⊔ Ai.deleteEdges {s(origVert b', origVert c')})
      (deleteVert Be (fVert sepTri) ⊔ Bi.deleteEdges {s(origVert c', origVert a')}) := by
  let v := fVert sepTri
  let Ae' := deleteVert Ae v
  let Be' := deleteVert Be v
  let Ai' := Ai.deleteEdges {s(origVert b', origVert c')}
  let Bi' := Bi.deleteEdges {s(origVert c', origVert a')}
  have hAe'_le : Ae' ≤ Ae := deleteVert_le Ae v
  have hBe'_le : Be' ≤ Be := deleteVert_le Be v
  have hAi'_le : Ai' ≤ Ai := deleteEdges_le _
  have hBi'_le : Bi' ≤ Bi := deleteEdges_le _
  have hAe_sup_Be : Ae' ⊔ Be' = stellationGraph T_ext.G (T_ext.innerFaces.erase sepTri) := by
    ext x y
    simp only [SimpleGraph.sup_adj, Ae', Be', deleteVert]
    constructor
    · rintro (⟨hA, hx, hy⟩ | ⟨hB, hx, hy⟩)
      · have hs : (stellationGraph T_ext.G T_ext.innerFaces).Adj x y := hext_e.le_stellation_left hA
        cases x <;> cases y <;> simp only [stellationGraph, Finset.mem_erase] at hs ⊢
        · exact hs
        · exact ⟨⟨fun h => hy (congrArg fVert h), hs.1⟩, hs.2⟩
        · exact ⟨⟨fun h => hx (congrArg fVert h), hs.1⟩, hs.2⟩
      · have hs : (stellationGraph T_ext.G T_ext.innerFaces).Adj x y := hext_e.le_stellation_right hB
        cases x <;> cases y <;> simp only [stellationGraph, Finset.mem_erase] at hs ⊢
        · exact hs
        · exact ⟨⟨fun h => hy (congrArg fVert h), hs.1⟩, hs.2⟩
        · exact ⟨⟨fun h => hx (congrArg fVert h), hs.1⟩, hs.2⟩
    · intro hs
      have hne_xy : x ≠ v ∧ y ≠ v := by
        cases x <;> cases y <;> simp only [stellationGraph, Finset.mem_erase] at hs
        · exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
        · exact ⟨Sum.inl_ne_inr, fun h => hs.1.1 (Sum.inr.inj h)⟩
        · exact ⟨fun h => hs.1.1 (Sum.inr.inj h), Sum.inl_ne_inr⟩
      have hs' : (stellationGraph T_ext.G T_ext.innerFaces).Adj x y := by
        cases x <;> cases y <;> simp only [stellationGraph, Finset.mem_erase] at hs ⊢
        · exact hs
        · exact ⟨hs.1.2, hs.2⟩
        · exact ⟨hs.1.2, hs.2⟩
      rw [← hext_e.hpart] at hs'
      rcases hs' with hA | hB
      · exact Or.inl ⟨hA, hne_xy.1, hne_xy.2⟩
      · exact Or.inr ⟨hB, hne_xy.1, hne_xy.2⟩
  have hAi'_not_bc : ¬ Ai'.Adj (origVert b') (origVert c') := fun h =>
    (deleteEdges_adj.mp h).2 (Set.mem_singleton _)
  have hBi'_not_bc : ¬ Bi'.Adj (origVert b') (origVert c') := fun h =>
    hext_i.not_adj_right_of_left hAi_bc_br.1 (hBi'_le h)
  have hBi'_not_ca : ¬ Bi'.Adj (origVert c') (origVert a') := fun h =>
    (deleteEdges_adj.mp h).2 (Set.mem_singleton _)
  have hAi'_not_ca : ¬ Ai'.Adj (origVert c') (origVert a') := fun h =>
    hext_i.not_adj_left_of_right hBi_ca_br.1 (hAi'_le h)
  have hbc_ext : T_ext.G.Adj b' c' := by
    have hmem_b : b' ∈ sepTri.1 := hsep_eq ▸ by simp
    have hmem_c : c' ∈ sepTri.1 := hsep_eq ▸ by simp
    rcases (T_ext.mem_innerFaces_iff sepTri).mp hsep_mem_ext with ⟨d, _, hd_eq⟩
    have htri := T_ext.emb.triFace_props d (T_ext.htri d)
    have hd_set : ({d.1.1, d.1.2, (T_ext.emb.φ d).1.2} : Finset V) = sepTri.1 := by
      rw [← hd_eq]; exact (T_ext.emb.triOfFaceDart_eq_mkTri d (T_ext.htri d)).symm
    rw [← hd_set] at hmem_b hmem_c
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_b hmem_c
    rcases hmem_b with rfl | rfl | rfl <;> rcases hmem_c with h | h | h
    · exact (hbc h.symm).elim
    · rw [h]; exact d.2
    · rw [h]; exact (T_ext.G.adj_comm _ _).mp htri.2.2.2.2.2.1
    · rw [h]; exact (T_ext.G.adj_comm _ _).mp d.2
    · exact (hbc h.symm).elim
    · rw [h]; exact htri.2.2.2.2.1
    · rw [h]; exact htri.2.2.2.2.2.1
    · rw [h]; exact (T_ext.G.adj_comm _ _).mp htri.2.2.2.2.1
    · exact (hbc h.symm).elim
  have hca_ext : T_ext.G.Adj c' a' := by
    have hmem_c : c' ∈ sepTri.1 := hsep_eq ▸ by simp
    have hmem_a : a' ∈ sepTri.1 := hsep_eq ▸ by simp
    rcases (T_ext.mem_innerFaces_iff sepTri).mp hsep_mem_ext with ⟨d, _, hd_eq⟩
    have htri := T_ext.emb.triFace_props d (T_ext.htri d)
    have hd_set : ({d.1.1, d.1.2, (T_ext.emb.φ d).1.2} : Finset V) = sepTri.1 := by
      rw [← hd_eq]; exact (T_ext.emb.triOfFaceDart_eq_mkTri d (T_ext.htri d)).symm
    rw [← hd_set] at hmem_c hmem_a
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_c hmem_a
    rcases hmem_c with rfl | rfl | rfl <;> rcases hmem_a with h | h | h
    · exact (hac h).elim
    · rw [h]; exact d.2
    · rw [h]; exact (T_ext.G.adj_comm _ _).mp htri.2.2.2.2.2.1
    · rw [h]; exact (T_ext.G.adj_comm _ _).mp d.2
    · exact (hac h).elim
    · rw [h]; exact htri.2.2.2.2.1
    · rw [h]; exact htri.2.2.2.2.2.1
    · rw [h]; exact (T_ext.G.adj_comm _ _).mp htri.2.2.2.2.1
    · exact (hac h).elim
  have hdisj : Disjoint (Ae' ⊔ Ai') (Be' ⊔ Bi') := by
    rw [disjoint_iff_inf_le]
    intro x y ⟨hA, hB⟩
    rcases hA with hAe' | hAi' <;> rcases hB with hBe' | hBi'
    · exact hext_e.not_adj_right_of_left (hAe'_le hAe') (hBe'_le hBe')
    · have hs1 : (stellationGraph T_ext.G (T_ext.innerFaces.erase sepTri)).Adj x y :=
        hAe_sup_Be ▸ Or.inl hAe'
      have hs2 : (stellationGraph T_int.G T_int.innerFaces).Adj x y :=
        hext_i.le_stellation_right (hBi'_le hBi')
      cases x with
      | inl u =>
        cases y with
        | inl w =>
          have hinf' : (T_ext.G ⊓ T_int.G).Adj u w := ⟨hs1, hs2⟩
          rw [hinf] at hinf'
          rcases hinf' with ⟨hne_uw, hu, hw⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
          rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
          · exact hne_uw rfl
          · exact hext_i.not_adj_right_of_left hAi_ab (hBi'_le hBi')
          · exact hBi'_not_ca hBi'.symm
          · exact hext_i.not_adj_right_of_left hAi_ab.symm (hBi'_le hBi')
          · exact hne_uw rfl
          · exact hBi'_not_bc hBi'
          · exact hBi'_not_ca hBi'
          · exact hBi'_not_bc hBi'.symm
          · exact hne_uw rfl
        | inr f => exact Finset.disjoint_left.mp hfaces_disj hs1.1 hs2.1
      | inr f =>
        cases y with
        | inl u => exact Finset.disjoint_left.mp hfaces_disj hs1.1 hs2.1
        | inr _ => exact hs1
    · have hs1 : (stellationGraph T_ext.G (T_ext.innerFaces.erase sepTri)).Adj x y :=
        hAe_sup_Be ▸ Or.inr hBe'
      have hs2 : (stellationGraph T_int.G T_int.innerFaces).Adj x y :=
        hext_i.le_stellation_left (hAi'_le hAi')
      cases x with
      | inl u =>
        cases y with
        | inl w =>
          have hinf' : (T_ext.G ⊓ T_int.G).Adj u w := ⟨hs1, hs2⟩
          rw [hinf] at hinf'
          rcases hinf' with ⟨hne_uw, hu, hw⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
          rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
          · exact hne_uw rfl
          · exact hext_e.not_adj_right_of_left hAe_ab (hBe'_le hBe')
          · exact hAi'_not_ca hAi'.symm
          · exact hext_e.not_adj_right_of_left hAe_ab.symm (hBe'_le hBe')
          · exact hne_uw rfl
          · exact hAi'_not_bc hAi'
          · exact hAi'_not_ca hAi'
          · exact hAi'_not_bc hAi'.symm
          · exact hne_uw rfl
        | inr f => exact Finset.disjoint_left.mp hfaces_disj hs1.1 hs2.1
      | inr f =>
        cases y with
        | inl u => exact Finset.disjoint_left.mp hfaces_disj hs1.1 hs2.1
        | inr _ => exact hs1
    · exact hext_i.not_adj_right_of_left (hAi'_le hAi') (hBi'_le hBi')
  have hpart : (Ae' ⊔ Ai') ⊔ (Be' ⊔ Bi') = stellationGraph T.G T.innerFaces := by
    have hre : (Ae' ⊔ Ai') ⊔ (Be' ⊔ Bi') = (Ae' ⊔ Be') ⊔ (Ai' ⊔ Bi') := by ac_rfl
    rw [hre, hAe_sup_Be]
    ext x y
    constructor
    · rintro (h1 | (h2 | h2))
      · have hle : stellationGraph T_ext.G (T_ext.innerFaces.erase sepTri) ≤
            stellationGraph T.G T.innerFaces := by
          rw [← hsup, ← hfaces_union, ← stellationGraph_sup]; exact le_sup_left
        exact hle h1
      · have hle : stellationGraph T_int.G T_int.innerFaces ≤
            stellationGraph T.G T.innerFaces := by
          rw [← hsup, ← hfaces_union, ← stellationGraph_sup]; exact le_sup_right
        exact hle (hext_i.le_stellation_left (hAi'_le h2))
      · have hle : stellationGraph T_int.G T_int.innerFaces ≤
            stellationGraph T.G T.innerFaces := by
          rw [← hsup, ← hfaces_union, ← stellationGraph_sup]; exact le_sup_right
        exact hle (hext_i.le_stellation_right (hBi'_le h2))
    · intro hs
      rw [← hsup, ← hfaces_union, ← stellationGraph_sup] at hs
      rcases hs with h1 | h2
      · exact Or.inl h1
      · rw [← hext_i.hpart] at h2
        rcases h2 with hAi | hBi
        · by_cases he : s(x, y) = s(origVert b', origVert c')
          · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl hbc_ext
            · exact Or.inl hbc_ext.symm
          · exact Or.inr (Or.inl (deleteEdges_adj.mpr ⟨hAi, he⟩))
        · by_cases he : s(x, y) = s(origVert c', origVert a')
          · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl hca_ext
            · exact Or.inl hca_ext.symm
          · exact Or.inr (Or.inr (deleteEdges_adj.mpr ⟨hBi, he⟩))
  have hsuppA : SupportedOn (Ae' ⊔ Ai') (stellVerts T.verts T.innerFaces : Set (StellVert V)) := by
    intro x y h
    have hs : (stellationGraph T.G T.innerFaces).Adj x y := hpart ▸ Or.inl h
    exact stellationGraph_supportedOn T.hsupp (fun f hf => T.innerFace_subset_verts hf) hs
  have hsuppB : SupportedOn (Be' ⊔ Bi') (stellVerts T.verts T.innerFaces : Set (StellVert V)) := by
    intro x y h
    have hs : (stellationGraph T.G T.innerFaces).Adj x y := hpart ▸ Or.inr h
    exact stellationGraph_supportedOn T.hsupp (fun f hf => T.innerFace_subset_verts hf) hs
  refine ⟨hdisj, hpart, hsuppA, hsuppB, ?_⟩
  intro f hf
  rw [← hfaces_union, Finset.mem_union] at hf
  rcases hf with hf_ext | hf_int
  · rw [Finset.mem_erase] at hf_ext
    obtain ⟨u, w, r, htri, huw, hwr, hru, hcase⟩ := hext_e.hext f hf_ext.2
    have hfv : fVert f ≠ v := fun h => hf_ext.1 (Sum.inr.inj h)
    refine ⟨u, w, r, htri, huw, hwr, hru, ?_⟩
    rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨Or.inl ⟨h1, hfv, Sum.inl_ne_inr⟩, Or.inl ⟨h2, hfv, Sum.inl_ne_inr⟩,
        Or.inl ⟨h3, hfv, Sum.inl_ne_inr⟩, Or.inl ⟨h4, Sum.inl_ne_inr, Sum.inl_ne_inr⟩⟩
    · exact Or.inr ⟨Or.inl ⟨h1, hfv, Sum.inl_ne_inr⟩, Or.inl ⟨h2, hfv, Sum.inl_ne_inr⟩,
        Or.inl ⟨h3, hfv, Sum.inl_ne_inr⟩, Or.inl ⟨h4, Sum.inl_ne_inr, Sum.inl_ne_inr⟩⟩
  · obtain ⟨u, w, r, htri, huw, hwr, hru, hcase⟩ := hext_i.hext f hf_int
    refine ⟨u, w, r, htri, huw, hwr, hru, ?_⟩
    rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have hne_uw : s(origVert u, origVert w) ≠ s(origVert b', origVert c') := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact hAi_bc_br.2 (fVert f) ⟨h1' ▸ h1.symm, h2' ▸ h2.symm⟩
        · exact hAi_bc_br.2 (fVert f) ⟨h2' ▸ h2.symm, h1' ▸ h1.symm⟩
      exact Or.inl
        ⟨Or.inr (deleteEdges_adj.mpr ⟨h1, by simp⟩), Or.inr (deleteEdges_adj.mpr ⟨h2, by simp⟩),
         Or.inr (deleteEdges_adj.mpr ⟨h3, by simp⟩), Or.inr (deleteEdges_adj.mpr ⟨h4, hne_uw⟩)⟩
    · have hne_uw : s(origVert u, origVert w) ≠ s(origVert c', origVert a') := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact hBi_ca_br.2 (fVert f) ⟨h1' ▸ h1.symm, h2' ▸ h2.symm⟩
        · exact hBi_ca_br.2 (fVert f) ⟨h2' ▸ h2.symm, h1' ▸ h1.symm⟩
      exact Or.inr
        ⟨Or.inr (deleteEdges_adj.mpr ⟨h1, by simp⟩), Or.inr (deleteEdges_adj.mpr ⟨h2, by simp⟩),
         Or.inr (deleteEdges_adj.mpr ⟨h3, by simp⟩), Or.inr (deleteEdges_adj.mpr ⟨h4, hne_uw⟩)⟩

/-! ### Main Theorem: Gonçalves's Property 17 -/

/-- **Gonçalves's Property 17**: Every finite `PlanarTriangulation V` admits an extendable
stellation `(A, B)` satisfying `Property17Inv T A B`. -/
theorem property_17 (T : PlanarTriangulation V) :
    ∃ A B : SimpleGraph (StellVert V), Property17Inv T A B := by
  classical
  suffices ∀ n : ℕ, ∀ T' : PlanarTriangulation V, T'.numEdges ≤ n →
      ∃ A B : SimpleGraph (StellVert V), Property17Inv T' A B from this T.numEdges T le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hle
    by_cases hsep : ∃ x y z : V, T.IsSeparating3Cycle x y z
    · rcases hsep with ⟨x, y, z, hsep_xyz⟩
      let res := T.splitSeparatingTriangle hsep_xyz
      let T_ext := res.T_ext
      let T_int0 := res.T_int
      have hxy : x ≠ y := T.G.ne_of_adj hsep_xyz.1
      have hxz : x ≠ z := (T.G.ne_of_adj hsep_xyz.2.2.1).symm
      have hyz : y ≠ z := T.G.ne_of_adj hsep_xyz.2.1
      let sepTri : Tri V := mkTri hxy hxz hyz
      have hText_lt : T_ext.numEdges < T.numEdges := res.hext_lt
      obtain ⟨Ae, Be, he⟩ := ih T_ext.numEdges (by omega) T_ext le_rfl
      obtain ⟨a', b', c', hsep_eq, hab, hbc, hca, hcase⟩ := he.hext.hext sepTri res.hsep_mem_ext
      have hac : a' ≠ c' := hca.symm
      have hset_abc_xyz : ({a', b', c'} : Finset V) = {x, y, z} := by
        rw [← hsep_eq]; rfl
      have hset_int : ({a', b', c'} : Finset V) = {T_int0.outerA, T_int0.outerB, T_int0.outerC} :=
        hset_abc_xyz.trans res.hint_outer_set.symm
      obtain ⟨T_int, hTi_V, hTi_G, hTi_F, hTi_A, hTi_B, hTi_C⟩ :=
        T_int0.reorientOuter a' b' c' hset_int hab hac hbc
      have hTi_num : T_int.numEdges = T_int0.numEdges := by
        unfold PlanarTriangulation.numEdges
        have h1 : T_int.G.edgeFinset = T_int0.G.edgeFinset := by
          ext e; simp only [mem_edgeFinset, hTi_G]
        exact congrArg Finset.card h1
      have hTint_lt : T_int.numEdges < T.numEdges := hTi_num ▸ res.hint_lt
      obtain ⟨Ai, Bi, hi⟩ := ih T_int.numEdges (by omega) T_int le_rfl
      let v := fVert sepTri
      let Ae' := deleteVert Ae v
      let Be' := deleteVert Be v
      let Ai' := Ai.deleteEdges {s(origVert b', origVert c')}
      let Bi' := Bi.deleteEdges {s(origVert c', origVert a')}
      let Se' : Set (StellVert V) := (stellVerts T_ext.verts T_ext.innerFaces : Set (StellVert V)) \ {v}
      let Si : Set (StellVert V) := (stellVerts T_int.verts T_int.innerFaces : Set (StellVert V))
      have hSe'_eq : Se' = (stellVerts T_ext.verts (T_ext.innerFaces.erase sepTri) : Set (StellVert V)) := by
        ext w; cases w with
        | inl u => simp [Se', v, stellVerts]
        | inr f => simp [Se', v, stellVerts, and_comm]
      have hSe'_inter_Si : Se' ∩ Si = {origVert a', origVert b', origVert c'} := by
        rw [hSe'_eq]
        change (stellVerts T_ext.verts (T_ext.innerFaces.erase sepTri) : Set (StellVert V)) ∩
            (stellVerts T_int.verts T_int.innerFaces : Set (StellVert V)) = _
        rw [hTi_V, hTi_F, ← Finset.coe_inter, stellVerts_inter_of_disj_faces res.hfaces_disj,
            res.hverts_inter, ← hset_abc_xyz]
        ext w; cases w <;> simp
      have hSe'_union_Si : Se' ∪ Si = (stellVerts T.verts T.innerFaces : Set (StellVert V)) := by
        rw [hSe'_eq]
        change (stellVerts T_ext.verts (T_ext.innerFaces.erase sepTri) : Set (StellVert V)) ∪
            (stellVerts T_int.verts T_int.innerFaces : Set (StellVert V)) = _
        rw [hTi_V, hTi_F, ← Finset.coe_union, stellVerts_union, res.hverts_union, res.hfaces_union]
      have hAe'_cog : IsCOG Ae' := he.hA_cog.deleteVert_isCOG v
      have hBe'_cog : IsCOG Be' := he.hB_cog.deleteVert_isCOG v
      have hAe'_supp : SupportedOn Ae' Se' := supportedOn_deleteVert he.hext.hsuppA
      have hBe'_supp : SupportedOn Be' Se' := supportedOn_deleteVert he.hext.hsuppB
      have hSe'_ne : Se'.Nonempty := by
        refine ⟨origVert a', ?_, Sum.inl_ne_inr⟩
        have ha_mem : a' ∈ T_ext.verts := by
          have : a' ∈ T_ext.verts ∩ T_int0.verts := res.hverts_inter.symm ▸ (hset_abc_xyz ▸ by simp)
          exact (Finset.mem_inter.mp this).1
        simpa [stellVerts] using ha_mem
      have hAi_ab_side : IsSide Ai (origVert a') (origVert b') := by
        rw [← hTi_A, ← hTi_B]; exact hi.hab_side
      have hAi_bc_br : IsCOGBridge Ai (origVert b') (origVert c') := by
        rw [← hTi_B, ← hTi_C]; exact hi.hbc_bridge
      have hBi_ca_br : IsCOGBridge Bi (origVert c') (origVert a') := by
        rw [← hTi_C, ← hTi_A]; exact hi.hca_bridge
      have hBi_2c : HasTwoCompsSep Bi Si (origVert b') (origVert c') := by
        rw [← hTi_B, ← hTi_C]; exact hi.hB_2comp
      have hsup' : T_ext.G ⊔ T_int.G = T.G := by rw [hTi_G]; exact res.hsup
      have hinf' : ∀ u w : V, (T_ext.G ⊓ T_int.G).Adj u w ↔
          u ≠ w ∧ u ∈ ({a', b', c'} : Finset V) ∧ w ∈ ({a', b', c'} : Finset V) := by
        intro u w; rw [hTi_G, res.hinf_adj, hset_abc_xyz]
      have hv_union' : T_ext.verts ∪ T_int.verts = T.verts := by rw [hTi_V]; exact res.hverts_union
      have hf_disj' : Disjoint (T_ext.innerFaces.erase sepTri) T_int.innerFaces := by
        rw [hTi_F]; exact res.hfaces_disj
      have hf_union' : (T_ext.innerFaces.erase sepTri) ∪ T_int.innerFaces = T.innerFaces := by
        rw [hTi_F]; exact res.hfaces_union
      have hab' : origVert a' ≠ origVert b' := fun h => hab (Sum.inl.inj h)
      have hac' : origVert a' ≠ origVert c' := fun h => hac (Sum.inl.inj h)
      have hbc' : origVert b' ≠ origVert c' := fun h => hbc (Sum.inl.inj h)
      -- Every neighbor of `v = fVert sepTri` in `Ae` or `Be` lies in `{origVert a', origVert b', origVert c'}`
      have hv_nbr_mem : ∀ z : StellVert V, (Ae ⊔ Be).Adj v z →
          z = origVert a' ∨ z = origVert b' ∨ z = origVert c' := by
        intro z hz
        rw [he.hext.hpart] at hz
        cases z with
        | inl u =>
          have hu : u ∈ sepTri.1 := hz.2
          rw [hsep_eq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        | inr _ => exact hz.elim
      rcases hcase with ⟨hva, hvb, hvc, hAe_ab⟩ | ⟨hva, hvb, hvc, hBe_ab⟩
      · -- Case 1: Support edge `a' b'` is in `A_e` (`v` has deg 2 in `A_e`, deg 1 in `B_e`)
        have hAe_clique : ∀ u w : StellVert V, Ae.Adj v u → Ae.Adj v w → u ≠ w → Ae.Adj u w := by
          intro u w hu hw hne
          have hu' := hv_nbr_mem u (Or.inl hu)
          have hw' := hv_nbr_mem w (Or.inl hw)
          rcases hu' with rfl | rfl | rfl
          · rcases hw' with rfl | rfl | rfl
            · exact (hne rfl).elim
            · exact hAe_ab
            · exact (he.hext.not_adj_right_of_left hw hvc).elim
          · rcases hw' with rfl | rfl | rfl
            · exact hAe_ab.symm
            · exact (hne rfl).elim
            · exact (he.hext.not_adj_right_of_left hw hvc).elim
          · exact (he.hext.not_adj_right_of_left hu hvc).elim
        have hBe_clique : ∀ u w : StellVert V, Be.Adj v u → Be.Adj v w → u ≠ w → Be.Adj u w := by
          intro u w hu hw hne
          have hu' := hv_nbr_mem u (Or.inr hu)
          have hw' := hv_nbr_mem w (Or.inr hw)
          rcases hu' with rfl | rfl | rfl
          · exact (he.hext.not_adj_right_of_left hva hu).elim
          · exact (he.hext.not_adj_right_of_left hvb hu).elim
          · rcases hw' with rfl | rfl | rfl
            · exact (he.hext.not_adj_right_of_left hva hw).elim
            · exact (he.hext.not_adj_right_of_left hvb hw).elim
            · exact (hne rfl).elim
        have hAe'_conn : ConnectedOn Ae' Se' :=
          connectedOn_deleteVert_of_nbrs_clique he.hA_conn hSe'_ne hAe_clique
        have hBe'_2c : HasTwoCompsSep Be' Se' (origVert T.outerB) (origVert T.outerC) := by
          rw [← res.hext_outerB, ← res.hext_outerC]
          exact hasTwoCompsSep_deleteVert_of_nbrs_clique he.hB_2comp Sum.inl_ne_inr Sum.inl_ne_inr hBe_clique
        have hAe'_ab_side : IsSide Ae' (origVert a') (origVert b') :=
          he.hA_cog.isSide_deleteVert_of_common_neighbor hAe_ab hva.symm hvb.symm
        have hA_glue := glue_deleteBridge_twoComp hAe'_cog hi.hA_cog hAe'_supp hi.hext.hsuppA
          hi.hA_conn hSe'_inter_Si hAe'_ab_side hAi_ab_side hAi_bc_br hab' hac' hbc'
        have hB_glue := glue_deleteBridge_threeComp hBe'_cog hi.hB_cog hBe'_supp hi.hext.hsuppB
          hBi_2c hSe'_inter_Si hBi_ca_br
        have hext_all := extendableStellation_sep3_glue hsep_eq hab hac hbc hsup' hinf'
          hv_union' res.hsep_mem_ext hf_disj' hf_union' he.hext hi.hext hAe_ab hAi_ab_side.1
          hAi_bc_br hBi_ca_br
        refine ⟨Ae' ⊔ Ai', Be' ⊔ Bi', ?_⟩
        refine
          { hext := hext_all
            hA_cog := hA_glue.1
            hB_cog := hB_glue.1
            hA_conn := hSe'_union_Si ▸ hA_glue.2.1 hAe'_conn
            hB_2comp := hSe'_union_Si ▸ hB_glue.2.2.1 _ _ hBe'_2c
            hab_side := ?_
            hbc_bridge := ?_
            hca_bridge := ?_ }
        · have hab_e : IsSide Ae (origVert T.outerA) (origVert T.outerB) := by
            rw [← res.hext_outerA, ← res.hext_outerB]; exact he.hab_side
          by_cases heq : s(origVert T.outerA, origVert T.outerB) = s(origVert a', origVert b')
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
              have hbr : IsCOGBridge Ae' (origVert a') (origVert b') :=
                isCOGBridge_deleteVert_of_isSide_common (h1 ▸ h2 ▸ hab_e) hva hvb
              exact hA_glue.2.2.2.2.1 hbr
            · rw [h1, h2]
              have hbr : IsCOGBridge Ae' (origVert a') (origVert b') :=
                isCOGBridge_deleteVert_of_isSide_common (h1 ▸ h2 ▸ hab_e.symm) hva hvb
              exact (hA_glue.2.2.2.2.1 hbr).symm
          · exact hA_glue.2.2.2.1 _ _ (isSide_deleteVert hab_e Sum.inl_ne_inr Sum.inl_ne_inr) heq
        · have hbc_e : IsCOGBridge Ae (origVert T.outerB) (origVert T.outerC) := by
            rw [← res.hext_outerB, ← res.hext_outerC]; exact he.hbc_bridge
          have hne_bc : s(origVert T.outerB, origVert T.outerC) ≠ s(origVert a', origVert b') := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hbc_e.2 v ⟨h1.symm ▸ hva.symm, h2.symm ▸ hvb.symm⟩
            · exact hbc_e.2 v ⟨h1.symm ▸ hvb.symm, h2.symm ▸ hva.symm⟩
          exact hA_glue.2.2.2.2.2 _ _ (isCOGBridge_deleteVert hbc_e Sum.inl_ne_inr Sum.inl_ne_inr) hne_bc
        · have hca_e : IsCOGBridge Be (origVert T.outerC) (origVert T.outerA) := by
            rw [← res.hext_outerC, ← res.hext_outerA]; exact he.hca_bridge
          exact hB_glue.2.2.2.2 _ _ (isCOGBridge_deleteVert hca_e Sum.inl_ne_inr Sum.inl_ne_inr)
      · -- Case 2: Support edge `a' b'` is in `B_e` (`v` has deg 2 in `B_e`, deg 1 in `A_e`)
        have hBe_clique : ∀ u w : StellVert V, Be.Adj v u → Be.Adj v w → u ≠ w → Be.Adj u w := by
          intro u w hu hw hne
          have hu' := hv_nbr_mem u (Or.inr hu)
          have hw' := hv_nbr_mem w (Or.inr hw)
          rcases hu' with rfl | rfl | rfl
          · rcases hw' with rfl | rfl | rfl
            · exact (hne rfl).elim
            · exact hBe_ab
            · exact (he.hext.not_adj_left_of_right hw hvc).elim
          · rcases hw' with rfl | rfl | rfl
            · exact hBe_ab.symm
            · exact (hne rfl).elim
            · exact (he.hext.not_adj_left_of_right hw hvc).elim
          · exact (he.hext.not_adj_left_of_right hu hvc).elim
        have hAe_clique : ∀ u w : StellVert V, Ae.Adj v u → Ae.Adj v w → u ≠ w → Ae.Adj u w := by
          intro u w hu hw hne
          have hu' := hv_nbr_mem u (Or.inl hu)
          have hw' := hv_nbr_mem w (Or.inl hw)
          rcases hu' with rfl | rfl | rfl
          · exact (he.hext.not_adj_left_of_right hva hu).elim
          · exact (he.hext.not_adj_left_of_right hvb hu).elim
          · rcases hw' with rfl | rfl | rfl
            · exact (he.hext.not_adj_left_of_right hva hw).elim
            · exact (he.hext.not_adj_left_of_right hvb hw).elim
            · exact (hne rfl).elim
        have hAe'_conn : ConnectedOn Ae' Se' :=
          connectedOn_deleteVert_of_nbrs_clique he.hA_conn hSe'_ne hAe_clique
        have hBe'_2c : HasTwoCompsSep Be' Se' (origVert T.outerB) (origVert T.outerC) := by
          rw [← res.hext_outerB, ← res.hext_outerC]
          exact hasTwoCompsSep_deleteVert_of_nbrs_clique he.hB_2comp Sum.inl_ne_inr Sum.inl_ne_inr hBe_clique
        have hBe'_ab_side : IsSide Be' (origVert a') (origVert b') :=
          he.hB_cog.isSide_deleteVert_of_common_neighbor hBe_ab hva.symm hvb.symm
        have hA_glue := glue_deleteBridge_threeComp hAe'_cog hi.hB_cog hAe'_supp hi.hext.hsuppB
          hBi_2c hSe'_inter_Si hBi_ca_br
        have hB_glue := glue_deleteBridge_twoComp hBe'_cog hi.hA_cog hBe'_supp hi.hext.hsuppA
          hi.hA_conn hSe'_inter_Si hBe'_ab_side hAi_ab_side hAi_bc_br hab' hac' hbc'
        have hext_swap := extendableStellation_sep3_glue hsep_eq hab hac hbc hsup' hinf'
          hv_union' res.hsep_mem_ext hf_disj' hf_union' he.hext.symm hi.hext hBe_ab hAi_ab_side.1
          hAi_bc_br hBi_ca_br
        refine ⟨Ae' ⊔ Bi', Be' ⊔ Ai', ?_⟩
        refine
          { hext := hext_swap.symm
            hA_cog := hA_glue.1
            hB_cog := hB_glue.1
            hA_conn := hSe'_union_Si ▸ hA_glue.2.1 hAe'_conn
            hB_2comp := hSe'_union_Si ▸ hB_glue.2.2.1 _ _ hBe'_2c
            hab_side := ?_
            hbc_bridge := ?_
            hca_bridge := ?_ }
        · have hab_e : IsSide Ae (origVert T.outerA) (origVert T.outerB) := by
            rw [← res.hext_outerA, ← res.hext_outerB]; exact he.hab_side
          exact hA_glue.2.2.2.1 _ _ (isSide_deleteVert hab_e Sum.inl_ne_inr Sum.inl_ne_inr)
        · have hbc_e : IsCOGBridge Ae (origVert T.outerB) (origVert T.outerC) := by
            rw [← res.hext_outerB, ← res.hext_outerC]; exact he.hbc_bridge
          exact hA_glue.2.2.2.2 _ _ (isCOGBridge_deleteVert hbc_e Sum.inl_ne_inr Sum.inl_ne_inr)
        · have hca_e : IsCOGBridge Be (origVert T.outerC) (origVert T.outerA) := by
            rw [← res.hext_outerC, ← res.hext_outerA]; exact he.hca_bridge
          have hne_ca : s(origVert T.outerC, origVert T.outerA) ≠ s(origVert a', origVert b') := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hca_e.2 v ⟨h1.symm ▸ hva.symm, h2.symm ▸ hvb.symm⟩
            · exact hca_e.2 v ⟨h1.symm ▸ hvb.symm, h2.symm ▸ hva.symm⟩
          exact hB_glue.2.2.2.2.2 _ _ (isCOGBridge_deleteVert hca_e Sum.inl_ne_inr Sum.inl_ne_inr) hne_ca
    · push Not at hsep
      exact property_17_no_sep3 T hsep

end

end OuterplanarPartition
