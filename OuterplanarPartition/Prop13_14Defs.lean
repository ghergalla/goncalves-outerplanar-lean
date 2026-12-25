import OuterplanarPartition.CombinatorialMap
import OuterplanarPartition.OuterplanarGluing

/-!
# Invariants and Reusable Gluing Combinators for Properties 13 & 14

This module defines the exact formal invariants of Daniel Gonçalves's Properties 13 & 14
(matching `src/opd/verify.py`) and proves the four reusable COG gluing combinators shared
across all 11 inductive cases:
1. `IsCOG.glue_twoComp_to_twoComp`: glues a 2-comp COG separating `{u, v}` onto another 2-comp COG.
2. `IsCOG.glue_bridge_side_fan`: splits a COG along a bridge `u-v` into two components, glues a
   connected fan COG along side `v-w` on the `v`-component, and 1-sums the `u`-component at `u`.
3. `IsCOG.glue_along_bridge_path`: glues along any chordless `Nodup` path of `IsCOGBridge`s in `G2`
   (using `IsCOG.glueAlongBridges` + a 10-line bridge-separation proof).
4. `buildFanCOG`: builds a triangulated fan COG around a hub `v` over `e_nodes` with capped
   f-vertices (`k = 0 .. m - 1`) in one reusable induction.
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

section GluingCombinators

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Gluing a 2-component COG `G2` (separating `u` and `v`) to a 2-component COG `G1` (separating
`x` and `y`) along `S1 ∩ S2 = {u, v}` via two `oneSum`s (unconditionally, regardless of which
components of `G1` contain `u` and `v`). -/
theorem IsCOG.glue_twoComp_to_twoComp {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {x y u v : V}
    (hG1 : IsCOG G1) (hG2 : IsCOG G2)
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (hinter : S1 ∩ S2 = {u, v})
    (h2c1 : HasTwoCompsSep G1 S1 x y)
    (h2c2 : HasTwoCompsSep G2 S2 u v) :
    IsCOG (G1 ⊔ G2) ∧
    HasTwoCompsSep (G1 ⊔ G2) (S1 ∪ S2) x y ∧
    (∀ a b : V, IsSide G1 a b → IsSide (G1 ⊔ G2) a b) ∧
    (∀ a b : V, IsCOGBridge G1 a b → IsCOGBridge (G1 ⊔ G2) a b) ∧
    (∀ a b : V, IsSide G2 a b → IsSide (G1 ⊔ G2) a b) ∧
    (∀ a b : V, IsCOGBridge G2 a b → IsCOGBridge (G1 ⊔ G2) a b) := by
  have hu_inter : u ∈ S1 ∩ S2 := hinter.symm ▸ Set.mem_insert u {v}
  have hv_inter : v ∈ S1 ∩ S2 := hinter.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  let Cu : Set V := {z ∈ S2 | G2.Reachable u z}
  let Cv : Set V := {z ∈ S2 | G2.Reachable v z}
  let Gu := restrictSet G2 Cu
  let Gv := restrictSet G2 Cv
  have hu_Cu : u ∈ Cu := ⟨h2c2.1, Reachable.rfl⟩
  have hv_Cv : v ∈ Cv := ⟨h2c2.2.1, Reachable.rfl⟩
  have hu_not_Cv : u ∉ Cv := fun ⟨_, hr⟩ => h2c2.2.2.1 hr.symm
  have hv_not_Cu : v ∉ Cu := fun ⟨_, hr⟩ => h2c2.2.2.1 hr
  have hCu_disj_Cv : Disjoint Cu Cv := by
    rw [Set.disjoint_left]; intro z hzu hzv; exact h2c2.2.2.1 (hzu.2.trans hzv.2.symm)
  have hCu_union_Cv : Cu ∪ Cv = S2 := by
    ext z; constructor
    · rintro (h | h) <;> exact h.1
    · intro hz; rcases h2c2.2.2.2 z hz with h | h
      · exact Or.inl ⟨hz, h.symm⟩
      · exact Or.inr ⟨hz, h.symm⟩
  have hG2_eq : G2 = Gu ⊔ Gv := by
    ext a b; constructor
    · intro hab
      have ha2 : a ∈ S2 := (h2 hab).1; have hb2 : b ∈ S2 := (h2 hab).2
      rcases h2c2.2.2.2 a ha2 with hau | hav
      · exact Or.inl ⟨hab, ⟨ha2, hau.symm⟩, ⟨hb2, hau.symm.trans hab.reachable⟩⟩
      · exact Or.inr ⟨hab, ⟨ha2, hav.symm⟩, ⟨hb2, hav.symm.trans hab.reachable⟩⟩
    · rintro (h | h) <;> exact h.1
  have hS1_inter_Cu : S1 ∩ Cu = {u} := by
    ext z; constructor
    · rintro ⟨hz1, hzu⟩
      have hz_uv : z ∈ ({u, v} : Set V) := hinter ▸ ⟨hz1, hzu.1⟩
      rcases hz_uv with rfl | rfl
      · rfl
      · exact (hv_not_Cu hzu).elim
    · rintro rfl; exact ⟨hu_inter.1, hu_Cu⟩
  have h1u_inter_Cv : (S1 ∪ Cu) ∩ Cv = {v} := by
    ext z; constructor
    · rintro ⟨hz1 | hzu, hzv⟩
      · have hz_uv : z ∈ ({u, v} : Set V) := hinter ▸ ⟨hz1, hzv.1⟩
        rcases hz_uv with rfl | rfl
        · exact (hu_not_Cv hzv).elim
        · rfl
      · exact (Set.disjoint_left.mp hCu_disj_Cv hzu hzv).elim
    · rintro rfl; exact ⟨Or.inl hv_inter.1, hv_Cv⟩
  have hGu_cog : IsCOG Gu := hG2.restrictSet_isCOG Cu
  have hGv_cog : IsCOG Gv := hG2.restrictSet_isCOG Cv
  have hGu_supp : SupportedOn Gu Cu := restrictSet_supportedOn G2 Cu
  have hGv_supp : SupportedOn Gv Cv := restrictSet_supportedOn G2 Cv
  have hGu_conn : ConnectedOn Gu Cu := by
    have hr : ∀ z ∈ Cu, Gu.Reachable u z := fun z hz => by
      obtain ⟨p⟩ := hz.2
      have hsub : ∀ {a b : V} (q : G2.Walk a b), a ∈ Cu → Gu.Reachable a b := fun q => by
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
      have hsub : ∀ {a b : V} (q : G2.Walk a b), a ∈ Cv → Gv.Reachable a b := fun q => by
        induction q with
        | nil => intro _; exact Reachable.rfl
        | cons h12 _ ih =>
          intro ha1
          have ha2 : _ ∈ Cv := ⟨(h2 h12).2, ha1.2.trans h12.reachable⟩
          exact (show Gv.Adj _ _ from ⟨h12, ha1, ha2⟩).reachable.trans (ih ha2)
      exact hsub p hv_Cv
    exact ⟨⟨v, hv_Cv⟩, fun a ha b hb => (hr a ha).symm.trans (hr b hb)⟩
  have h1u_cog : IsCOG (G1 ⊔ Gu) := hG1.oneSum hGu_cog h1 hGu_supp hS1_inter_Cu.subset
  have h1u_supp : SupportedOn (G1 ⊔ Gu) (S1 ∪ Cu) := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (h1 h).1, Or.inl (h1 h).2⟩
    · exact ⟨Or.inr (hGu_supp h).1, Or.inr (hGu_supp h).2⟩
  have h1u_2c : HasTwoCompsSep (G1 ⊔ Gu) (S1 ∪ Cu) x y :=
    h2c1.oneSum_left h1 hGu_supp hS1_inter_Cu hGu_conn
  have hall_eq : G1 ⊔ G2 = (G1 ⊔ Gu) ⊔ Gv := by rw [hG2_eq, sup_assoc]
  have hS_eq : S1 ∪ S2 = (S1 ∪ Cu) ∪ Cv := by rw [← hCu_union_Cv, Set.union_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hall_eq]; exact h1u_cog.oneSum hGv_cog h1u_supp hGv_supp h1u_inter_Cv.subset
  · rw [hall_eq, hS_eq]; exact h1u_2c.oneSum_left h1u_supp hGv_supp h1u_inter_Cv hGv_conn
  · intro a b hs; rw [hall_eq]
    exact (hs.oneSum_left h1 hGu_supp hS1_inter_Cu).oneSum_left h1u_supp hGv_supp h1u_inter_Cv
  · intro a b hb; rw [hall_eq]
    exact (hb.oneSum_left h1 hGu_supp hS1_inter_Cu).oneSum_left h1u_supp hGv_supp h1u_inter_Cv
  · intro a b hs; rw [hall_eq]
    have ha2 := (h2 hs.1).1; have hb2 := (h2 hs.1).2
    rcases h2c2.2.2.2 a ha2 with hau | hav
    · have hab_u : Gu.Adj a b := ⟨hs.1, ⟨ha2, hau.symm⟩, ⟨hb2, hau.symm.trans hs.1.reachable⟩⟩
      have hsu : IsSide Gu a b := ⟨hab_u, fun w1 w2 a1 b1 a2 b2 => hs.2 w1 w2 a1.1 b1.1 a2.1 b2.1⟩
      exact (hsu.oneSum_right h1 hGu_supp hS1_inter_Cu).oneSum_left h1u_supp hGv_supp h1u_inter_Cv
    · have hab_v : Gv.Adj a b := ⟨hs.1, ⟨ha2, hav.symm⟩, ⟨hb2, hav.symm.trans hs.1.reachable⟩⟩
      have hsv : IsSide Gv a b := ⟨hab_v, fun w1 w2 a1 b1 a2 b2 => hs.2 w1 w2 a1.1 b1.1 a2.1 b2.1⟩
      exact hsv.oneSum_right h1u_supp hGv_supp h1u_inter_Cv
  · intro a b hb; rw [hall_eq]
    have ha2 := (h2 hb.1).1; have hb2 := (h2 hb.1).2
    rcases h2c2.2.2.2 a ha2 with hau | hav
    · have hab_u : Gu.Adj a b := ⟨hb.1, ⟨ha2, hau.symm⟩, ⟨hb2, hau.symm.trans hb.1.reachable⟩⟩
      have hbu : IsCOGBridge Gu a b := ⟨hab_u, fun w ⟨a1, b1⟩ => hb.2 w ⟨a1.1, b1.1⟩⟩
      exact (hbu.oneSum_right h1 hGu_supp hS1_inter_Cu).oneSum_left h1u_supp hGv_supp h1u_inter_Cv
    · have hab_v : Gv.Adj a b := ⟨hb.1, ⟨ha2, hav.symm⟩, ⟨hb2, hav.symm.trans hb.1.reachable⟩⟩
      have hbv : IsCOGBridge Gv a b := ⟨hab_v, fun w ⟨a1, b1⟩ => hb.2 w ⟨a1.1, b1.1⟩⟩
      exact hbv.oneSum_right h1u_supp hGv_supp h1u_inter_Cv

/-- **Bridge-Side Fan Gluing Combinator** (used in Cases 1.4.1, 1.4.2, 2.2.2, and 2.2.4):
Given a connected COG `G1` on `S1` where `u-v` is a bridge (`IsCOGBridge G1 u v`) and `v-w` is a
side (`IsSide G1 v w`, with `w ≠ u`), and a connected COG `G2` on `S2` with `S1 ∩ S2 = {u, v, w}`
such that `G2.Adj u v`, `IsSide G2 v w`, and `IsCOGBridge G2 v w` OR `IsSide G2 v w` (in fact we
only need `IsSide G2 v w` AND `u ∉ S2_other`? Wait: `u ∈ S2` is adjacent to `v` in `G2`!):
Delete the bridge `u-v` from `G1` to split `G1` into `G1_u` (on `Cu`) and `G1_v` (on `Cv`,
containing `v, w`), glue `G2` to `G1_v` along side `v-w` (`twoSum_side`), and 1-sum `G1_u` at `u`!
Proves `IsCOG (G1 ⊔ G2)`, `ConnectedOn (G1 ⊔ G2) (S1 ∪ S2)`, and preserves ALL sides & bridges
of `G1` (other than `u-v` and `v-w`) and ALL sides & bridges of `G2` (other than `v-w` when
`G1_v` has a common neighbor, or ALL of `G2` if `IsCOGBridge G1 v w`)! -/
theorem IsCOG.glue_bridge_side_fan {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v w : V}
    (hG1 : IsCOG G1) (hG2 : IsCOG G2)
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (hconn1 : ConnectedOn G1 S1) (hconn2 : ConnectedOn G2 S2)
    (hinter : S1 ∩ S2 = {u, v, w})
    (hbr_uv : IsCOGBridge G1 u v)
    (hside_vw1 : IsSide G1 v w)
    (huv2 : G2.Adj u v)
    (hside_vw2 : IsSide G2 v w)
    (hw_ne_u : w ≠ u) :
    IsCOG (G1 ⊔ G2) ∧
    ConnectedOn (G1 ⊔ G2) (S1 ∪ S2) ∧
    (∀ a b : V, IsSide G2 a b → s(a, b) ≠ s(v, w) → IsSide (G1 ⊔ G2) a b) ∧
    (∀ a b : V, IsCOGBridge G2 a b → s(a, b) ≠ s(v, w) → IsCOGBridge (G1 ⊔ G2) a b) ∧
    (∀ a b : V, IsCOGBridge G1 a b → s(a, b) ≠ s(u, v) → s(a, b) ≠ s(v, w) → IsCOGBridge (G1 ⊔ G2) a b) ∧
    (∀ a b : V, IsSide G1 a b → s(a, b) ≠ s(u, v) → s(a, b) ≠ s(v, w) → IsSide (G1 ⊔ G2) a b) := by
  have hu1 : u ∈ S1 := (h1 hbr_uv.1).1
  have hv1 : v ∈ S1 := (h1 hbr_uv.1).2
  have hw1 : w ∈ S1 := (h1 hside_vw1.1).2
  have huv_ne : u ≠ v := G1.ne_of_adj hbr_uv.1
  have hvw_ne : v ≠ w := G1.ne_of_adj hside_vw1.1
  have hbridge : G1.IsBridge s(u, v) := ((hG1.2.isCOGBridge_iff_isBridge).mp hbr_uv).2
  let H : SimpleGraph V := G1.deleteEdges {s(u, v)}
  have hnot_reach : ¬ H.Reachable u v := by
    rw [SimpleGraph.isBridge_iff] at hbridge
    exact hbridge
  have hH_cog : IsCOG H := hG1.deleteEdges_of_bridges {s(u, v)} (fun e he => by
    rw [Set.mem_singleton_iff] at he; rwa [he])
  have hH_le : H ≤ G1 := deleteEdges_le _
  have hH_supp : SupportedOn H S1 := fun a b h => h1 (hH_le h)
  -- Every `z ∈ S1` is reachable in `H` from either `u` or `v`!
  have hH_2c : HasTwoCompsSep H S1 u v := by
    refine ⟨hu1, hv1, hnot_reach, fun z hz => ?_⟩
    obtain ⟨p⟩ := hconn1.2 z hz u hu1
    have haux : ∀ {a b : V} (q : G1.Walk a b),
        (H.Reachable b u ∨ H.Reachable b v) → (H.Reachable a u ∨ H.Reachable a v) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y c hxy _ ih =>
        intro hb
        by_cases he : s(x, y) = s(u, v)
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl Reachable.rfl
          · exact Or.inr Reachable.rfl
        · have hxyH : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
          rcases ih hb with h | h
          · exact Or.inl (hxyH.reachable.trans h)
          · exact Or.inr (hxyH.reachable.trans h)
    exact haux p (Or.inl Reachable.rfl)
  let Cu : Set V := {z ∈ S1 | H.Reachable u z}
  let Cv : Set V := {z ∈ S1 | H.Reachable v z}
  let Gu := restrictSet H Cu
  let Gv := restrictSet H Cv
  have hu_Cu : u ∈ Cu := ⟨hu1, Reachable.rfl⟩
  have hv_Cv : v ∈ Cv := ⟨hv1, Reachable.rfl⟩
  have hvw_H : H.Adj v w := deleteEdges_adj.mpr ⟨hside_vw1.1, fun he => by
    rcases Sym2.eq_iff.mp he with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact huv_ne h1'.symm
    · exact hw_ne_u h2'⟩
  have hw_Cv : w ∈ Cv := ⟨hw1, hvw_H.reachable⟩
  have hu_not_Cv : u ∉ Cv := fun ⟨_, hr⟩ => hnot_reach hr.symm
  have hv_not_Cu : v ∉ Cu := fun ⟨_, hr⟩ => hnot_reach hr
  have hw_not_Cu : w ∉ Cu := fun ⟨_, hr⟩ => hnot_reach (hr.trans hvw_H.reachable.symm)
  have hCu_disj_Cv : Disjoint Cu Cv := by
    rw [Set.disjoint_left]; intro z hzu hzv; exact hnot_reach (hzu.2.trans hzv.2.symm)
  have hCu_union_Cv : Cu ∪ Cv = S1 := by
    ext z; constructor
    · rintro (h | h) <;> exact h.1
    · intro hz; rcases hH_2c.2.2.2 z hz with h | h
      · exact Or.inl ⟨hz, h.symm⟩
      · exact Or.inr ⟨hz, h.symm⟩
  have hH_eq : H = Gu ⊔ Gv := by
    ext a b; constructor
    · intro hab
      have ha1 : a ∈ S1 := (hH_supp hab).1; have hb1 : b ∈ S1 := (hH_supp hab).2
      rcases hH_2c.2.2.2 a ha1 with hau | hav
      · exact Or.inl ⟨hab, ⟨ha1, hau.symm⟩, ⟨hb1, hau.symm.trans hab.reachable⟩⟩
      · exact Or.inr ⟨hab, ⟨ha1, hav.symm⟩, ⟨hb1, hav.symm.trans hab.reachable⟩⟩
    · rintro (h | h) <;> exact h.1
  have hG1_G2_eq : G1 ⊔ G2 = Gu ⊔ (Gv ⊔ G2) := by
    ext a b
    simp only [SimpleGraph.sup_adj]
    constructor
    · rintro (h1ab | h2ab)
      · by_cases he : s(a, b) = s(u, v)
        · right; right
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv2
          · exact huv2.symm
        · have habH : H.Adj a b := deleteEdges_adj.mpr ⟨h1ab, he⟩
          rw [hH_eq] at habH
          rcases habH with hu_ab | hv_ab
          · exact Or.inl hu_ab
          · exact Or.inr (Or.inl hv_ab)
      · exact Or.inr (Or.inr h2ab)
    · rintro (hu_ab | hv_ab | h2ab)
      · exact Or.inl (hH_le hu_ab.1)
      · exact Or.inl (hH_le hv_ab.1)
      · exact Or.inr h2ab
  have hCv_inter_S2 : Cv ∩ S2 = {v, w} := by
    ext z; constructor
    · rintro ⟨hzv, hz2⟩
      have hz3 : z ∈ ({u, v, w} : Set V) := hinter ▸ ⟨hzv.1, hz2⟩
      rcases hz3 with rfl | rfl | rfl
      · exact (hu_not_Cv hzv).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hv_Cv, (h2 huv2).2⟩
      · exact ⟨hw_Cv, (h2 hside_vw2.1).2⟩
  have hCu_inter : Cu ∩ (Cv ∪ S2) = {u} := by
    ext z; constructor
    · rintro ⟨hzu, hzv | hz2⟩
      · exact (Set.disjoint_left.mp hCu_disj_Cv hzu hzv).elim
      · have hz3 : z ∈ ({u, v, w} : Set V) := hinter ▸ ⟨hzu.1, hz2⟩
        rcases hz3 with rfl | rfl | rfl
        · rfl
        · exact (hv_not_Cu hzu).elim
        · exact (hw_not_Cu hzu).elim
    · rintro rfl; exact ⟨hu_Cu, Or.inr (h2 huv2).1⟩
  have hGu_cog : IsCOG Gu := hH_cog.restrictSet_isCOG Cu
  have hGv_cog : IsCOG Gv := hH_cog.restrictSet_isCOG Cv
  have hGu_supp : SupportedOn Gu Cu := restrictSet_supportedOn H Cu
  have hGv_supp : SupportedOn Gv Cv := restrictSet_supportedOn H Cv
  have hGv_side_vw : IsSide Gv v w :=
    ⟨⟨hvw_H, hv_Cv, hw_Cv⟩, fun z1 z2 a1 b1 a2 b2 =>
      hside_vw1.2 z1 z2 (hH_le a1.1) (hH_le b1.1) (hH_le a2.1) (hH_le b2.1)⟩
  have hGv2_cog : IsCOG (Gv ⊔ G2) :=
    hGv_cog.twoSum_side hG2 hGv_supp h2 hCv_inter_S2.subset hGv_side_vw hside_vw2
  have hGv2_supp : SupportedOn (Gv ⊔ G2) (Cv ∪ S2) := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (hGv_supp h).1, Or.inl (hGv_supp h).2⟩
    · exact ⟨Or.inr (h2 h).1, Or.inr (h2 h).2⟩
  have hall_cog : IsCOG (G1 ⊔ G2) := by
    rw [hG1_G2_eq]; exact hGu_cog.oneSum hGv2_cog hGu_supp hGv2_supp hCu_inter.subset
  have hall_conn : ConnectedOn (G1 ⊔ G2) (S1 ∪ S2) :=
    ConnectedOn.of_sup_overlap hconn1 hconn2 hu1 (h2 huv2).1
  have hside_G2 : ∀ a b : V, IsSide G2 a b → s(a, b) ≠ s(v, w) → IsSide (G1 ⊔ G2) a b := by
    intro a b hs hne
    rw [hG1_G2_eq]
    have hs1 : IsSide (Gv ⊔ G2) a b := by
      rw [sup_comm]
      refine ⟨Or.inl hs.1, fun z1 z2 a1 b1 a2 b2 => ?_⟩
      have ⟨p1, q1⟩ := common_neighbor_twoSum_left h2 hGv_supp
        (by rw [Set.inter_comm, hCv_inter_S2]) hside_vw2.1 hs.1 hne a1 b1
      have ⟨p2, q2⟩ := common_neighbor_twoSum_left h2 hGv_supp
        (by rw [Set.inter_comm, hCv_inter_S2]) hside_vw2.1 hs.1 hne a2 b2
      exact hs.2 z1 z2 p1 q1 p2 q2
    exact hs1.oneSum_right hGu_supp hGv2_supp hCu_inter
  have hbr_G2 : ∀ a b : V, IsCOGBridge G2 a b → s(a, b) ≠ s(v, w) → IsCOGBridge (G1 ⊔ G2) a b := by
    intro a b hb hne
    rw [hG1_G2_eq]
    have hb1 : IsCOGBridge (Gv ⊔ G2) a b := by
      rw [sup_comm]
      refine ⟨Or.inl hb.1, fun z ⟨a1, b1⟩ => ?_⟩
      exact hb.2 z (common_neighbor_twoSum_left h2 hGv_supp
        (by rw [Set.inter_comm, hCv_inter_S2]) hside_vw2.1 hb.1 hne a1 b1)
    exact hb1.oneSum_right hGu_supp hGv2_supp hCu_inter
  have hbr_G1 : ∀ a b : V, IsCOGBridge G1 a b → s(a, b) ≠ s(u, v) → s(a, b) ≠ s(v, w) →
      IsCOGBridge (G1 ⊔ G2) a b := by
    intro a b hb hne_uv hne_vw
    rw [hG1_G2_eq]
    have habH : H.Adj a b := deleteEdges_adj.mpr ⟨hb.1, hne_uv⟩
    have ha1 := (h1 hb.1).1; have hb1 := (h1 hb.1).2
    rcases hH_2c.2.2.2 a ha1 with hau | hav
    · have hab_u : Gu.Adj a b := ⟨habH, ⟨ha1, hau.symm⟩, ⟨hb1, hau.symm.trans habH.reachable⟩⟩
      have hbu : IsCOGBridge Gu a b := ⟨hab_u, fun z ⟨a1, b1⟩ => hb.2 z ⟨hH_le a1.1, hH_le b1.1⟩⟩
      exact hbu.oneSum_left hGu_supp hGv2_supp hCu_inter
    · have hab_v : Gv.Adj a b := ⟨habH, ⟨ha1, hav.symm⟩, ⟨hb1, hav.symm.trans habH.reachable⟩⟩
      have hbv : IsCOGBridge Gv a b := ⟨hab_v, fun z ⟨a1, b1⟩ => hb.2 z ⟨hH_le a1.1, hH_le b1.1⟩⟩
      have hbv2 : IsCOGBridge (Gv ⊔ G2) a b :=
        ⟨Or.inl hbv.1, fun z ⟨a1, b1⟩ =>
          hbv.2 z (common_neighbor_twoSum_left hGv_supp h2 hCv_inter_S2.subset hGv_side_vw.1 hbv.1 hne_vw a1 b1)⟩
      exact hbv2.oneSum_right hGu_supp hGv2_supp hCu_inter
  have hside_G1 : ∀ a b : V, IsSide G1 a b → s(a, b) ≠ s(u, v) → s(a, b) ≠ s(v, w) →
      IsSide (G1 ⊔ G2) a b := by
    intro a b hs hne_uv hne_vw
    rw [hG1_G2_eq]
    have habH : H.Adj a b := deleteEdges_adj.mpr ⟨hs.1, hne_uv⟩
    have ha1 := (h1 hs.1).1; have hb1 := (h1 hs.1).2
    rcases hH_2c.2.2.2 a ha1 with hau | hav
    · have hab_u : Gu.Adj a b := ⟨habH, ⟨ha1, hau.symm⟩, ⟨hb1, hau.symm.trans habH.reachable⟩⟩
      have hsu : IsSide Gu a b := ⟨hab_u, fun z1 z2 a1 b1 a2 b2 =>
        hs.2 z1 z2 (hH_le a1.1) (hH_le b1.1) (hH_le a2.1) (hH_le b2.1)⟩
      exact hsu.oneSum_left hGu_supp hGv2_supp hCu_inter
    · have hab_v : Gv.Adj a b := ⟨habH, ⟨ha1, hav.symm⟩, ⟨hb1, hav.symm.trans habH.reachable⟩⟩
      have hsv : IsSide Gv a b := ⟨hab_v, fun z1 z2 a1 b1 a2 b2 =>
        hs.2 z1 z2 (hH_le a1.1) (hH_le b1.1) (hH_le a2.1) (hH_le b2.1)⟩
      have hsv2 : IsSide (Gv ⊔ G2) a b :=
        ⟨Or.inl hsv.1, fun z1 z2 a1 b1 a2 b2 => by
          have ⟨p1, q1⟩ := common_neighbor_twoSum_left hGv_supp h2 hCv_inter_S2.subset hGv_side_vw.1 hsv.1 hne_vw a1 b1
          have ⟨p2, q2⟩ := common_neighbor_twoSum_left hGv_supp h2 hCv_inter_S2.subset hGv_side_vw.1 hsv.1 hne_vw a2 b2
          exact hsv.2 z1 z2 p1 q1 p2 q2⟩
      exact hsv2.oneSum_right hGu_supp hGv2_supp hCu_inter
  exact ⟨hall_cog, hall_conn, hside_G2, hbr_G2, hbr_G1, hside_G1⟩

/-- **Bridge-Path Gluing Combinator** (used in Cases 1.4.2, 2.2.3, and 2.2.4):
Glues a COG `G2` onto a COG `G1` when `S1 ∩ S2 = P.toFinset` for a `Nodup` path `P` (`1 ≤ P.length`)
whose consecutive edges lie in `G1` AND are `IsCOGBridge`s of `G2`.
Proves `IsCOG (G1 ⊔ G2)`, `ConnectedOn`, and preserves EVERY `IsSide` & `IsCOGBridge` of `G1` and
every non-`P`-edge `IsSide` & `IsCOGBridge` of `G2`! -/
theorem IsCOG.glue_along_bridge_path {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (hG1 : IsCOG G1) (hG2 : IsCOG G2)
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (P : List V) (_hP_pos : 1 ≤ P.length) (hP_nodup : P.Nodup)
    (hinter : S1 ∩ S2 = (P.toFinset : Set V))
    (hP_G1 : ∀ (k : ℕ) (hk : k + 1 < P.length), G1.Adj (P[k]'(by omega)) (P[k + 1]'hk))
    (hP_br2 : ∀ (k : ℕ) (hk : k + 1 < P.length), IsCOGBridge G2 (P[k]'(by omega)) (P[k + 1]'hk)) :
    let F : Set (Sym2 V) := {e | ∃ (k : ℕ) (hk : k + 1 < P.length), e = s(P[k]'(by omega), P[k + 1]'hk)}
    IsCOG (G1 ⊔ G2) ∧
    (∀ a b : V, IsSide G1 a b → IsSide (G1 ⊔ G2) a b) ∧
    (∀ a b : V, IsCOGBridge G1 a b → IsCOGBridge (G1 ⊔ G2) a b) ∧
    (∀ a b : V, IsSide G2 a b → s(a, b) ∉ F → IsSide (G1 ⊔ G2) a b) ∧
    (∀ a b : V, IsCOGBridge G2 a b → s(a, b) ∉ F → IsCOGBridge (G1 ⊔ G2) a b) := by
  intro F
  have hF_in_G1 : ∀ a b : V, s(a, b) ∈ F → G2.Adj a b → G1.Adj a b := by
    rintro a b ⟨k, hk, he⟩ _
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hP_G1 k hk
    · exact (hP_G1 k hk).symm
  have hF_bridge : ∀ e ∈ F, G2.IsBridge e := by
    rintro e ⟨k, hk, rfl⟩
    exact ((hG2.2.isCOGBridge_iff_isBridge).mp (hP_br2 k hk)).2
  -- Key separation: no two distinct vertices of `S1` are reachable in `G2.deleteEdges F`!
  have hsep : ∀ x ∈ S1, ∀ y ∈ S1, (G2.deleteEdges F).Reachable x y → x = y := by
    intro x hx1 y hy1 ⟨q⟩
    by_contra hxy
    have hx2 : x ∈ S2 := by
      cases q with
      | nil => exact (hxy rfl).elim
      | cons h12 _ => exact (h2 (deleteEdges_adj.mp h12).1).1
    have hy2 : y ∈ S2 := by
      cases q with
      | nil => exact (hxy rfl).elim
      | cons h12 q' =>
        have hlast : ∀ {a b : V} (w0 : (G2.deleteEdges F).Walk a b), a ∈ S2 → b ∈ S2 := by
          intro a b w0 ha
          induction w0 with
          | nil => exact ha
          | cons hab _ ih => exact ih (h2 (deleteEdges_adj.mp hab).1).2
        exact hlast q' (h2 (deleteEdges_adj.mp h12).1).2
    have hxP : x ∈ P := List.mem_toFinset.mp (show x ∈ (P.toFinset : Set V) from hinter ▸ ⟨hx1, hx2⟩)
    have hyP : y ∈ P := List.mem_toFinset.mp (show y ∈ (P.toFinset : Set V) from hinter ▸ ⟨hy1, hy2⟩)
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxP
    obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hyP
    have hij_ne : i ≠ j := fun h => hxy (by subst h; rw [← hix, ← hjy])
    have hcore : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length), a < b →
        (G2.deleteEdges F).Reachable (P[a]'ha) (P[b]'hb) → False := by
      intro a b ha hb hlt hrab
      let e : Sym2 V := s(P[a]'ha, P[a + 1]'(by omega))
      have hbr_e : G2.IsBridge e := hF_bridge e ⟨a, by omega, rfl⟩
      have hnot_r : ¬ (G2.deleteEdges {e}).Reachable (P[a]'ha) (P[a + 1]'(by omega)) :=
        SimpleGraph.isBridge_iff.mp hbr_e
      have hq_e : (G2.deleteEdges {e}).Reachable (P[a]'ha) (P[b]'hb) :=
        reachable_mono (fun u v huv =>
          deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp huv).1,
            fun he' => (deleteEdges_adj.mp huv).2 (he' ▸ ⟨a, by omega, rfl⟩)⟩) hrab
      have hpath_e : ∀ (m : ℕ) (hm : a + 1 + m < P.length),
          (G2.deleteEdges {e}).Reachable (P[a + 1]'(by omega)) (P[a + 1 + m]'hm) := by
        intro m; induction m with
        | zero => intro _; exact Reachable.rfl
        | succ r ihr =>
          intro hr
          have hstep : (G2.deleteEdges {e}).Adj (P[a + 1 + r]'(by omega)) (P[a + 1 + r + 1]'hr) := by
            refine deleteEdges_adj.mpr ⟨(hP_br2 (a + 1 + r) hr).1, fun heq => ?_⟩
            have hinj := List.nodup_iff_injective_get.mp hP_nodup
            rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨_, h2'⟩
            · have := congrArg Fin.val (hinj (h1' : P.get ⟨a + 1 + r, by omega⟩ = P.get ⟨a, ha⟩))
              dsimp at this; omega
            · have := congrArg Fin.val (hinj (h2' : P.get ⟨a + 1 + r + 1, hr⟩ = P.get ⟨a, ha⟩))
              dsimp at this; omega
          exact (ihr (by omega)).trans hstep.reachable
      have hr_tail : (G2.deleteEdges {e}).Reachable (P[a + 1]'(by omega)) (P[b]'hb) := by
        have h1 := hpath_e (b - (a + 1)) (by omega)
        have hidx : a + 1 + (b - (a + 1)) = b := by omega
        simp_rw [hidx] at h1
        exact h1
      exact hnot_r (hq_e.trans hr_tail.symm)
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact hcore i j hi hj hlt (by rw [hix, hjy]; exact ⟨q⟩)
    · exact hcore j i hj hi hgt (by rw [hjy, hix]; exact ⟨q.reverse⟩)
  exact
    ⟨hG1.glueAlongBridges hG2 h1 h2 F hF_in_G1 hF_bridge hsep,
     fun a b hs => hs.glueAlongBridges_left h1 h2 F hF_in_G1 hsep,
     fun a b hb => hb.glueAlongBridges_left h1 h2 F hF_in_G1 hsep,
     fun a b hs hnot => hs.glueAlongBridges_right h1 h2 F hF_in_G1 hsep hnot,
     fun a b hb hnot => hb.glueAlongBridges_right h1 h2 F hF_in_G1 hsep hnot⟩

/-- Inductive fan-COG builder: builds a COG incrementally from `m = 0` (`singleEdgeGraph v e_0`)
up to `m` triangles, capping every rim edge `e_k e_{k+1}` with `ef_k`!
Using this inductive definition (instead of `foldl`) makes the COG, `ConnectedOn`, `SupportedOn`,
`IsSide`, and edge membership proofs completely trivial by induction on `m`! -/
def cappedRimFan (v : V) (e_nodes : List V) (ef : List (Tri V)) :
    (m : ℕ) → m < e_nodes.length → m ≤ ef.length → SimpleGraph (StellVert V)
  | 0, h0, _ => singleEdgeGraph (origVert v) (origVert (e_nodes[0]'h0))
  | m + 1, hm, hmf =>
    cappedRimFan v e_nodes ef m (by omega) (by omega)
      ⊔ triangleCap (origVert v) (origVert (e_nodes[m]'(by omega))) (origVert (e_nodes[m + 1]'hm))
      ⊔ triangleCap (origVert (e_nodes[m]'(by omega))) (origVert (e_nodes[m + 1]'hm))
          (fVert (ef[m]'(by omega)))

/-- Vertex set of `cappedRimFan v e_nodes ef m`. -/
def cappedRimFanVerts (v : V) (e_nodes : List V) (ef : List (Tri V)) (m : ℕ) : Set (StellVert V) :=
  {origVert v} ∪
  {x | ∃ (k : ℕ) (hk : k < e_nodes.length), k ≤ m ∧ x = origVert (e_nodes[k]'hk)} ∪
  {x | ∃ (k : ℕ) (hk : k < ef.length), k < m ∧ x = fVert (ef[k]'hk)}

lemma cappedRimFan_props (v : V) (e_nodes : List V) (ef : List (Tri V))
    (he_nodup : e_nodes.Nodup) (hef_nodup : ef.Nodup) (hv_not_e : v ∉ e_nodes)
    (m : ℕ) (hm : m < e_nodes.length) (hmf : m ≤ ef.length) :
    let F := cappedRimFan v e_nodes ef m hm hmf
    let S := cappedRimFanVerts v e_nodes ef m
    IsCOG F ∧
    SupportedOn F S ∧
    ConnectedOn F S ∧
    IsSide F (origVert v) (origVert (e_nodes[m]'hm)) ∧
    IsSide F (origVert v) (origVert (e_nodes[0]'(by omega))) ∧
    (m = 0 → IsCOGBridge F (origVert v) (origVert (e_nodes[0]'(by omega)))) ∧
    (∀ (k : ℕ) (hk : k < e_nodes.length), k ≤ m → F.Adj (origVert v) (origVert (e_nodes[k]'hk))) ∧
    (∀ (k : ℕ) (hk : k + 1 < e_nodes.length), k < m →
      F.Adj (origVert (e_nodes[k]'(by omega))) (origVert (e_nodes[k + 1]'hk))) ∧
    (∀ (k : ℕ) (hk : k < ef.length) (_hkm : k < m),
      F.Adj (fVert (ef[k]'hk)) (origVert (e_nodes[k]'(by omega))) ∧
      F.Adj (fVert (ef[k]'hk)) (origVert (e_nodes[k + 1]'(by omega)))) ∧
    (∀ x y : StellVert V, F.Adj x y →
      (∃ (k : ℕ) (hk : k < e_nodes.length), k ≤ m ∧
        s(x, y) = s(origVert v, origVert (e_nodes[k]'hk))) ∨
      (∃ (k : ℕ) (hk : k + 1 < e_nodes.length), k < m ∧
        s(x, y) = s(origVert (e_nodes[k]'(by omega)), origVert (e_nodes[k + 1]'hk))) ∨
      (∃ (k : ℕ) (hk : k < ef.length) (_hkm : k < m),
        (s(x, y) = s(fVert (ef[k]'hk), origVert (e_nodes[k]'(by omega))) ∨
         s(x, y) = s(fVert (ef[k]'hk), origVert (e_nodes[k + 1]'(by omega)))))) := by
  induction m with
  | zero =>
    have hne : origVert v ≠ origVert (e_nodes[0]'hm) := fun h =>
      hv_not_e (Sum.inl.inj h ▸ List.getElem_mem hm)
    have hS_eq : cappedRimFanVerts v e_nodes ef 0 = {origVert v, origVert (e_nodes[0]'hm)} := by
      ext x; simp only [cappedRimFanVerts, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Nat.le_zero, Nat.not_lt_zero, false_and, exists_false, or_false]
      constructor
      · rintro (rfl | ⟨k, hk, rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨0, hm, rfl, rfl⟩
    refine ⟨singleEdge_isCOG hne, ?_, ?_, (singleEdge_isCOGBridge hne).isSide,
      (singleEdge_isCOGBridge hne).isSide, fun _ => singleEdge_isCOGBridge hne,
      fun k hk hk0 => by
        have hk0' : k = 0 := by omega
        subst hk0'
        exact singleEdgeGraph_self_adj hne,
      fun _ _ h => by omega, fun _ _ h => by omega, ?_⟩
    · rw [hS_eq]; exact singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl)
    · rw [hS_eq]; exact singleEdge_connectedOn hne
    · intro x y hxy
      left; refine ⟨0, hm, le_rfl, ?_⟩
      rcases hxy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
  | succ r ihr =>
    obtain ⟨hcog_r, hsupp_r, hconn_r, hside_last_r, hside_first_r, _, hspokes_r, hrims_r, hcaps_r, hedges_r⟩ :=
      ihr (by omega) (by omega)
    let Fr := cappedRimFan v e_nodes ef r (by omega) (by omega)
    let Sr := cappedRimFanVerts v e_nodes ef r
    let er := e_nodes[r]'(by omega)
    let er1 := e_nodes[r + 1]'hm
    let fr := ef[r]'(by omega)
    have her1_not_Sr : origVert er1 ∉ Sr := by
      rintro ((h | ⟨k, hk, hkr, h⟩) | ⟨k, hk, _, h⟩)
      · exact hv_not_e ((Sum.inl.inj h).symm ▸ List.getElem_mem hm)
      · have heq := Sum.inl.inj h
        have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
          (heq : e_nodes.get ⟨r + 1, hm⟩ = e_nodes.get ⟨k, hk⟩))
        dsimp at hfin; omega
      · exact Sum.inl_ne_inr h
    have hstep1 := hcog_r.attachTriangle_cap hsupp_r hside_last_r her1_not_Sr
    let F1 := Fr ⊔ triangleCap (origVert v) (origVert er) (origVert er1)
    let S1 := Sr ∪ {origVert er1}
    have hv_Sr : origVert v ∈ Sr := Or.inl (Or.inl rfl)
    have her_Sr : origVert er ∈ Sr := Or.inl (Or.inr ⟨r, by omega, le_rfl, rfl⟩)
    have hsupp_1 : SupportedOn F1 S1 := fun x y h => by
      rcases h with h | h
      · exact ⟨Or.inl (hsupp_r h).1, Or.inl (hsupp_r h).2⟩
      · exact triangleCap_supportedOn (Or.inl hv_Sr) (Or.inl her_Sr) (Or.inr rfl) h
    have hfr_not_S1 : fVert fr ∉ S1 := by
      rintro (((h | ⟨k, hk, _, h⟩) | ⟨k, hk, hkr, h⟩) | h)
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl h
      · have heq := Sum.inr.inj h
        have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hef_nodup)
          (heq : ef.get ⟨r, by omega⟩ = ef.get ⟨k, hk⟩))
        dsimp at hfin; omega
      · exact Sum.inr_ne_inl h
    have hstep2 := hstep1.1.attachTriangle_cap hsupp_1 hstep1.2.2.1 hfr_not_S1
    have hS_eq : cappedRimFanVerts v e_nodes ef (r + 1) = S1 ∪ {fVert fr} := by
      ext x; simp only [cappedRimFanVerts, S1, Sr, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ((rfl | ⟨k, hk, hkr, rfl⟩) | ⟨k, hk, hkr, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · by_cases h : k = r + 1
          · subst h; exact Or.inl (Or.inr rfl)
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk, by omega, rfl⟩)))
        · by_cases h : k = r
          · subst h; exact Or.inr rfl
          · exact Or.inl (Or.inl (Or.inr ⟨k, hk, by omega, rfl⟩))
      · rintro ((((rfl | ⟨k, hk, hkr, rfl⟩) | ⟨k, hk, hkr, rfl⟩) | rfl) | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨k, hk, by omega, rfl⟩)
        · exact Or.inr ⟨k, hk, by omega, rfl⟩
        · exact Or.inl (Or.inr ⟨r + 1, hm, le_rfl, rfl⟩)
        · exact Or.inr ⟨r, by omega, by omega, rfl⟩
    have hv_ne_er1 : origVert v ≠ origVert er1 := fun h =>
      hv_not_e (Sum.inl.inj h ▸ List.getElem_mem hm)
    have her_ne_fr : origVert er ≠ fVert fr := Sum.inl_ne_inr
    have hconn_1 : ConnectedOn F1 S1 := by
      have htri_conn : ConnectedOn (triangleCap (origVert v) (origVert er) (origVert er1))
          ({origVert v, origVert er1} : Set (StellVert V)) := by
        refine ⟨⟨origVert v, Or.inl rfl⟩, fun x hx y hy => ?_⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Reachable.rfl
        · exact SimpleGraph.Adj.reachable (show (triangleCap _ _ _).Adj _ _ from
            Or.inl (singleEdgeGraph_self_adj hv_ne_er1))
        · exact SimpleGraph.Adj.reachable (show (triangleCap _ _ _).Adj _ _ from
            Or.inl (singleEdgeGraph_self_adj hv_ne_er1).symm)
        · exact Reachable.rfl
      have hS1_eq : S1 = Sr ∪ {origVert v, origVert er1} := by
        ext z; simp only [S1, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
        constructor
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr rfl)
        · rintro (h | rfl | rfl)
          · exact Or.inl h
          · exact Or.inl hv_Sr
          · exact Or.inr rfl
      rw [hS1_eq]
      exact ConnectedOn.of_sup_overlap hconn_r htri_conn hv_Sr (Or.inl rfl)
    have hconn_2 : ConnectedOn (F1 ⊔ triangleCap (origVert er) (origVert er1) (fVert fr))
        (S1 ∪ {fVert fr}) := by
      have htri_conn : ConnectedOn (triangleCap (origVert er) (origVert er1) (fVert fr))
          ({origVert er, fVert fr} : Set (StellVert V)) := by
        refine ⟨⟨origVert er, Or.inl rfl⟩, fun x hx y hy => ?_⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Reachable.rfl
        · exact SimpleGraph.Adj.reachable (show (triangleCap _ _ _).Adj _ _ from
            Or.inl (singleEdgeGraph_self_adj her_ne_fr))
        · exact SimpleGraph.Adj.reachable (show (triangleCap _ _ _).Adj _ _ from
            Or.inl (singleEdgeGraph_self_adj her_ne_fr).symm)
        · exact Reachable.rfl
      have hS2_eq : S1 ∪ {fVert fr} = S1 ∪ {origVert er, fVert fr} := by
        ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
        constructor
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr rfl)
        · rintro (h | rfl | rfl)
          · exact Or.inl h
          · exact Or.inl (Or.inl her_Sr)
          · exact Or.inr rfl
      rw [hS2_eq]
      exact ConnectedOn.of_sup_overlap hconn_1 htri_conn (Or.inl her_Sr) (Or.inl rfl)
    have hside_v_er1 : IsSide (F1 ⊔ triangleCap (origVert er) (origVert er1) (fVert fr))
        (origVert v) (origVert er1) := by
      apply hstep2.2.2.2.1 _ _ hstep1.2.1
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hv_not_e (Sum.inl.inj h1 ▸ List.getElem_mem (by omega))
      · exact hv_not_e (Sum.inl.inj h1 ▸ List.getElem_mem hm)
    have hside_v_e0 : IsSide (F1 ⊔ triangleCap (origVert er) (origVert er1) (fVert fr))
        (origVert v) (origVert (e_nodes[0]'(by omega))) := by
      by_cases hr0 : r = 0
      · subst hr0
        have hbr0 : IsCOGBridge Fr (origVert v) (origVert (e_nodes[0]'(by omega))) := by
          have := ihr (by omega) (by omega)
          exact this.2.2.2.2.2.1 rfl
        have hside1 : IsSide F1 (origVert v) (origVert (e_nodes[0]'(by omega))) := hstep1.2.2.2.2.2 hbr0
        apply hstep2.2.2.2.1 _ _ hside1
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hv_not_e (Sum.inl.inj h1 ▸ List.getElem_mem (by omega))
        · exact hv_not_e (Sum.inl.inj h1 ▸ List.getElem_mem hm)
      · have hne1 : ¬ ((origVert v = origVert v ∧ origVert (e_nodes[0]'(by omega)) = origVert er) ∨
            (origVert v = origVert er ∧ origVert (e_nodes[0]'(by omega)) = origVert v)) := by
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
              (Sum.inl.inj h : e_nodes.get ⟨0, by omega⟩ = e_nodes.get ⟨r, by omega⟩))
            dsimp at hfin; omega
          · exact hv_not_e (Sum.inl.inj h ▸ List.getElem_mem (by omega))
        have hside1 := hstep1.2.2.2.1 _ _ hside_first_r hne1
        apply hstep2.2.2.2.1 _ _ hside1
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hv_not_e (Sum.inl.inj h1 ▸ List.getElem_mem (by omega))
        · exact hv_not_e (Sum.inl.inj h1 ▸ List.getElem_mem hm)
    have her_ne_er1 : origVert er ≠ origVert er1 := fun heq => by
      have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
        (Sum.inl.inj heq : e_nodes.get ⟨r, by omega⟩ = e_nodes.get ⟨r + 1, hm⟩))
      dsimp at hfin; omega
    refine ⟨hstep2.1, ?_, ?_, hside_v_er1, hside_v_e0, fun h => by omega, ?_, ?_, ?_, ?_⟩
    · rw [hS_eq]; intro x y h
      rcases h with h | h
      · exact ⟨Or.inl (hsupp_1 h).1, Or.inl (hsupp_1 h).2⟩
      · exact triangleCap_supportedOn (Or.inl (Or.inl her_Sr)) (Or.inl (Or.inr rfl)) (Or.inr rfl) h
    · rw [hS_eq]; exact hconn_2
    · intro k hk hkr
      by_cases h : k = r + 1
      · subst h; exact Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj hv_ne_er1)))
      · exact Or.inl (Or.inl (hspokes_r k hk (by omega)))
    · intro k hk hkr
      by_cases h : k = r
      · subst h; exact Or.inl (Or.inr (Or.inr (singleEdgeGraph_self_adj her_ne_er1)))
      · exact Or.inl (Or.inl (hrims_r k hk (by omega)))
    · intro k hk hkr
      by_cases h : k = r
      · subst h
        have her1_ne_fr : origVert er1 ≠ fVert fr := Sum.inl_ne_inr
        exact ⟨Or.inr (Or.inl (singleEdgeGraph_self_adj her_ne_fr).symm),
               Or.inr (Or.inr (singleEdgeGraph_self_adj her1_ne_fr).symm)⟩
      · exact ⟨Or.inl (Or.inl (hcaps_r k hk (by omega)).1),
               Or.inl (Or.inl (hcaps_r k hk (by omega)).2)⟩
    · intro x y hxy
      rcases hxy with (hFr | hcap1) | hcap2
      · rcases hedges_r x y hFr with ⟨k, hk, hkr, he⟩ | ⟨k, hk, hkr, he⟩ | ⟨k, hk, hkr, he⟩
        · exact Or.inl ⟨k, hk, by omega, he⟩
        · exact Or.inr (Or.inl ⟨k, hk, by omega, he⟩)
        · exact Or.inr (Or.inr ⟨k, hk, by omega, he⟩)
      · rcases hcap1 with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨r + 1, hm, le_rfl, rfl⟩
        · exact Or.inl ⟨r + 1, hm, le_rfl, Sym2.eq_swap⟩
        · exact Or.inr (Or.inl ⟨r, hm, by omega, rfl⟩)
        · exact Or.inr (Or.inl ⟨r, hm, by omega, Sym2.eq_swap⟩)
      · rcases hcap2 with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inr (Or.inr ⟨r, by omega, by omega, Or.inl Sym2.eq_swap⟩)
        · exact Or.inr (Or.inr ⟨r, by omega, by omega, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨r, by omega, by omega, Or.inr Sym2.eq_swap⟩)
        · exact Or.inr (Or.inr ⟨r, by omega, by omega, Or.inr rfl⟩)

end GluingCombinators

/-! ### Formal Definitions of Property 13 & Property 14 Invariants -/

section Prop13_14Invariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact conditions (a)–(g) of Gonçalves's Property 13 on stellation `W*` (matching `verify.py`). -/
structure Property13Inv (W : WTriangulation V) (a_path b_path c_path : List V)
    (tb : IsThreeBoundary W a_path b_path c_path)
    (A B : SimpleGraph (StellVert V)) : Prop where
  hext : ExtendableStellation W.G W.verts W.innerFaces A B
  hA_cog : IsCOG A
  hB_cog : IsCOG B
  hA_conn : ConnectedOn A (stellVerts W.verts W.innerFaces : Set (StellVert V))
  hB_2comp : HasTwoCompsSep B (stellVerts W.verts W.innerFaces : Set (StellVert V))
    (origVert (b_path[0]'(by have := tb.hb_len; omega)))
    (origVert (b_path[b_path.length - 1]'(by have := tb.hb_len; omega)))
  ha12_side : IsSide A
    (origVert (a_path[0]'(by have := tb.ha_len; omega)))
    (origVert (a_path[1]'(by have := tb.ha_len; omega)))
  ha_bridges : ∀ (i : ℕ) (hi : i + 1 < a_path.length), 1 ≤ i →
    IsCOGBridge B (origVert (a_path[i]'(by omega))) (origVert (a_path[i + 1]'hi))
  hb_bridges : ∀ (j : ℕ) (hj : j + 1 < b_path.length),
    IsCOGBridge A (origVert (b_path[j]'(by omega))) (origVert (b_path[j + 1]'hj))
  hc_bridges : ∀ (k : ℕ) (hk : k + 1 < c_path.length),
    IsCOGBridge B (origVert (c_path[k]'(by omega))) (origVert (c_path[k + 1]'hk))

/-- Geometric preconditions on `T_cur = T_{d_x a_y}` for Gonçalves's Property 14 (0-indexed `x`, `y`). -/
structure Prop14Preconds (T_cur : WTriangulation V) (a_path b_path c_path d_path : List V)
    (x y : ℕ) : Prop where
  ha_len : 2 ≤ a_path.length
  hb_len : 2 ≤ b_path.length
  hc_len : 2 ≤ c_path.length
  hd_pos : 1 ≤ d_path.length
  hx : x < d_path.length
  hy1 : 1 ≤ y
  hy : y < a_path.length
  hab_end : a_path[a_path.length - 1]'(by omega) = b_path[0]'(by omega)
  hbc_end : b_path[b_path.length - 1]'(by omega) = c_path[0]'(by omega)
  hca_end : c_path[c_path.length - 1]'(by omega) = a_path[0]'(by omega)
  houter : T_cur.outerCycle =
    [a_path[0]'(by omega)] ++ (d_path.drop x).reverse ++ (a_path.drop y).dropLast ++
    b_path.dropLast ++ c_path.dropLast
  hd_nodup : d_path.Nodup
  ha_chordless : ∀ (i j : ℕ) (hj : j < a_path.length) (_h1 : y ≤ i) (_h2 : i + 2 ≤ j),
    ¬ T_cur.G.Adj (a_path[i]'(by omega)) (a_path[j]'hj)
  hb_chordless : ∀ (i j : ℕ) (hj : j < b_path.length) (_h : i + 2 ≤ j),
    ¬ T_cur.G.Adj (b_path[i]'(by omega)) (b_path[j]'hj)
  hc_chordless : ∀ (i j : ℕ) (hj : j < c_path.length) (_h : i + 2 ≤ j),
    ¬ T_cur.G.Adj (c_path[i]'(by omega)) (c_path[j]'hj)
  hd_chordless : ∀ (i j : ℕ) (hj : j < d_path.length) (_h : i + 2 ≤ j),
    ¬ T_cur.G.Adj (d_path[i]'(by omega)) (d_path[j]'hj)
  hd_no_a1_chord : ∀ (k : ℕ) (hk : k + 1 < d_path.length),
    ¬ T_cur.G.Adj (d_path[k]'(by omega)) (a_path[0]'(by omega))
  hd_adj : ∀ (k : ℕ) (hk : k + 1 < d_path.length),
    T_cur.G.Adj (d_path[k]'(by omega)) (d_path[k + 1]'hk)
  hd_int : ∀ (k : ℕ) (hk : k < x),
    d_path[k]'(by omega) ∈ T_cur.verts ∧ d_path[k]'(by omega) ∉ T_cur.outerCycle
  hd0_b1 : T_cur.G.Adj (d_path[0]'(by omega)) (b_path[0]'(by omega))
  hd0_b2 : T_cur.G.Adj (d_path[0]'(by omega)) (b_path[1]'(by omega))
  hd0_face : ∃ tr ∈ T_cur.innerFaces,
    tr.1 = {b_path[0]'(by omega), b_path[1]'(by omega), d_path[0]'(by omega)}
  hprev_a_nbr : ∀ (k : ℕ) (hk : k < x), ∃ (w : ℕ) (hw : w < a_path.length),
    y ≤ w ∧ T_cur.G.Adj (d_path[k]'(by omega)) (a_path[w]'hw)

/-- Exact conditions (a)–(h) of Gonçalves's Property 14 on stellation `T_cur*` (matching `verify.py`). -/
structure Property14Inv (T_cur : WTriangulation V) (a_path b_path c_path d_path : List V)
    (x y : ℕ) (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)
    (A B : SimpleGraph (StellVert V)) : Prop where
  hext : ExtendableStellation T_cur.G T_cur.verts T_cur.innerFaces A B
  hA_cog : IsCOG A
  hB_cog : IsCOG B
  hA_conn : ConnectedOn A (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V))
  hB_2comp : HasTwoCompsSep B (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V))
    (origVert (b_path[0]'(by have := pre.hb_len; omega)))
    (origVert (b_path[b_path.length - 1]'(by have := pre.hb_len; omega)))
  ha1_ds_bridge : IsCOGBridge A
    (origVert (a_path[0]'(by have := pre.ha_len; omega)))
    (origVert (d_path[d_path.length - 1]'(by have := pre.hd_pos; omega)))
  hd_bridges : ∀ (i : ℕ) (hi : i + 1 < d_path.length), x ≤ i →
    IsCOGBridge A (origVert (d_path[i]'(by omega))) (origVert (d_path[i + 1]'hi))
  hdx_ay_side : IsSide A
    (origVert (d_path[x]'pre.hx))
    (origVert (a_path[y]'pre.hy))
  ha_bridges : ∀ (i : ℕ) (hi : i + 1 < a_path.length), y ≤ i →
    IsCOGBridge B (origVert (a_path[i]'(by omega))) (origVert (a_path[i + 1]'hi))
  hb_bridges : ∀ (j : ℕ) (hj : j + 1 < b_path.length),
    IsCOGBridge A (origVert (b_path[j]'(by omega))) (origVert (b_path[j + 1]'hj))
  hc_bridges : ∀ (k : ℕ) (hk : k + 1 < c_path.length),
    IsCOGBridge B (origVert (c_path[k]'(by omega))) (origVert (c_path[k + 1]'hk))

end Prop13_14Invariants

section SharedHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Inductive star of `m` pendant edges `{v - fVert fs[k] | k < m}` attached to `v : StellVert V`. -/
def pendantStar (v : StellVert V) (fs : List (Tri V)) :
    (m : ℕ) → m ≤ fs.length → SimpleGraph (StellVert V)
  | 0, _ => ⊥
  | m + 1, hm =>
    pendantStar v fs m (by omega) ⊔ singleEdgeGraph v (fVert (fs[m]'(by omega)))

def pendantStarVerts (fs : List (Tri V)) (m : ℕ) : Set (StellVert V) :=
  {x | ∃ (k : ℕ) (hk : k < fs.length), k < m ∧ x = fVert (fs[k]'hk)}

/-- Attaching a star of `m` distinct new f-vertices to a vertex `v ∈ S` preserves `IsCOG`,
`HasTwoCompsSep`, all `IsSide`s, and all `IsCOGBridge`s of `G`! -/
lemma IsCOG.attachPendantStar {G : SimpleGraph (StellVert V)} {S : Set (StellVert V)}
    {x y v : StellVert V}
    (hG : IsCOG G) (hsupp : SupportedOn G S) (hv : v ∈ S)
    (h2c : HasTwoCompsSep G S x y)
    (fs : List (Tri V)) (hfs_nodup : fs.Nodup)
    (hfs_fresh : ∀ (k : ℕ) (hk : k < fs.length), fVert (fs[k]'hk) ∉ S)
    (m : ℕ) (hm : m ≤ fs.length) :
    let H := G ⊔ pendantStar v fs m hm
    let S' := S ∪ pendantStarVerts fs m
    IsCOG H ∧
    SupportedOn H S' ∧
    HasTwoCompsSep H S' x y ∧
    (∀ a b : StellVert V, IsSide G a b → IsSide H a b) ∧
    (∀ a b : StellVert V, IsCOGBridge G a b → IsCOGBridge H a b) ∧
    (∀ (k : ℕ) (hk : k < fs.length), k < m → (pendantStar v fs m hm).Adj v (fVert (fs[k]'hk))) ∧
    (∀ a b : StellVert V, (pendantStar v fs m hm).Adj a b →
      ∃ (k : ℕ) (hk : k < fs.length), k < m ∧ s(a, b) = s(v, fVert (fs[k]'hk))) := by
  induction m with
  | zero =>
    have hS' : S ∪ pendantStarVerts fs 0 = S := by
      ext z; simp [pendantStarVerts]
    refine ⟨by simpa [pendantStar] using hG, by simpa [pendantStar, hS'] using hsupp,
      by simpa [pendantStar, hS'] using h2c,
      fun a b h => by simpa [pendantStar] using h,
      fun a b h => by simpa [pendantStar] using h,
      fun _ _ hk => by omega, fun a b h => h.elim⟩
  | succ r ihr =>
    obtain ⟨hcog_r, hsupp_r, h2c_r, hside_r, hbr_r, hadj_r, hedges_r⟩ := ihr (by omega)
    let fr := fs[r]'(by omega)
    let Hr := G ⊔ pendantStar v fs r (by omega)
    let Sr := S ∪ pendantStarVerts fs r
    have hfr_not_Sr : fVert fr ∉ Sr := by
      rintro (hS | ⟨k, hk, hkr, hEq⟩)
      · exact hfs_fresh r (by omega) hS
      · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hfs_nodup)
          (Sum.inr.inj hEq : fs.get ⟨r, by omega⟩ = fs.get ⟨k, hk⟩))
        dsimp at hfin; omega
    have hstep := hcog_r.attachPendantEdge hsupp_r (Or.inl hv) hfr_not_Sr
    have hv_ne_fr : v ≠ fVert fr := fun h => hfr_not_Sr (h ▸ Or.inl hv)
    have hH_eq : G ⊔ pendantStar v fs (r + 1) hm = Hr ⊔ singleEdgeGraph v (fVert fr) := by
      simp only [pendantStar, Hr, fr, sup_assoc]
    have hS_eq : S ∪ pendantStarVerts fs (r + 1) = Sr ∪ {fVert fr} := by
      ext z; simp only [Sr, pendantStarVerts, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨k, hk, hkr, rfl⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hk_r : k = r
          · subst hk_r; exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨k, hk, by omega, rfl⟩)
      · rintro ((h | ⟨k, hk, hkr, rfl⟩) | rfl)
        · exact Or.inl h
        · exact Or.inr ⟨k, hk, by omega, rfl⟩
        · exact Or.inr ⟨r, by omega, by omega, rfl⟩
    have hinter : Sr ∩ {v, fVert fr} = {v} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, rfl | rfl⟩
        · rfl
        · exact (hfr_not_Sr hz).elim
      · rintro rfl; exact ⟨Or.inl hv, Or.inl rfl⟩
    have hSr_union : Sr ∪ {v, fVert fr} = Sr ∪ {fVert fr} := by
      ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | rfl | rfl)
        · exact Or.inl h
        · exact Or.inl (Or.inl hv)
        · exact Or.inr rfl
      · rintro (h | rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr rfl)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hH_eq]; exact hstep.1
    · rw [hH_eq, hS_eq]
      intro a b h
      rcases h with h | h
      · exact ⟨Or.inl (hsupp_r h).1, Or.inl (hsupp_r h).2⟩
      · exact singleEdgeGraph_supportedOn (Or.inl (Or.inl hv)) (Or.inr rfl) h
    · rw [hH_eq, hS_eq, ← hSr_union]
      exact h2c_r.oneSum_left hsupp_r (singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl))
        hinter (singleEdge_connectedOn hv_ne_fr)
    · intro a b hs; rw [hH_eq]; exact hstep.2.2.1 a b (hside_r a b hs)
    · intro a b hb; rw [hH_eq]; exact hstep.2.2.2 a b (hbr_r a b hb)
    · intro k hk hkr
      by_cases hk_r : k = r
      · subst hk_r; exact Or.inr (singleEdgeGraph_self_adj hv_ne_fr)
      · exact Or.inl (hadj_r k hk (by omega))
    · intro a b hab
      rcases hab with h1 | h2
      · rcases hedges_r a b h1 with ⟨k, hk, hkr, he⟩
        exact ⟨k, hk, by omega, he⟩
      · refine ⟨r, by omega, by omega, ?_⟩
        rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap

/-- If `W` has outer cycle `[u, v, w]` and `{u, v, w}` is an inner face `tr ∈ W.innerFaces`,
then `W` is the single triangle `K_3` on `{u, v, w}` with `W.innerFaces = {tr}`! -/
lemma WTriangulation.K3_of_innerFace_eq_outer (W : WTriangulation V) {u v w : V}
    (houter : W.outerCycle = [u, v, w])
    {tr : Tri V} (htr : tr ∈ W.innerFaces) (htr_eq : tr.1 = {u, v, w}) :
    W.numEdges = 3 ∧
    W.verts = {u, v, w} ∧
    W.innerFaces = {tr} ∧
    W.G = singleEdgeGraph u v ⊔ singleEdgeGraph v w ⊔ singleEdgeGraph w u := by
  have hfin : W.outerCycle.toFinset = {u, v, w} := by
    rw [houter]; ext x; simp
  have hnot_gt : ¬ 3 < W.numEdges := fun hgt =>
    W.outerCycle_not_innerFace_of_gt_three hgt tr htr (htr_eq.trans hfin.symm)
  have hm3 : W.numEdges = 3 := by have := W.three_le_numEdges; omega
  obtain ⟨_, hG_cyc, hverts, ht3, hfaces⟩ := W.K3_props hm3
  have huv : u ≠ v := by
    have hn := W.houter_nodup; rw [houter] at hn; simp at hn; exact hn.1.1
  have hvw : v ≠ w := by
    have hn := W.houter_nodup; rw [houter] at hn; simp at hn; exact hn.2
  have hwu : w ≠ u := by
    have hn := W.houter_nodup; rw [houter] at hn; simp at hn; exact Ne.symm hn.1.2
  have htr_eq_cyc : tr = ⟨W.outerCycle.toFinset, ht3⟩ := Subtype.ext (htr_eq.trans hfin.symm)
  refine ⟨hm3, hverts.trans hfin, by rw [hfaces, htr_eq_cyc], ?_⟩
  rw [hG_cyc]
  ext a b
  rw [cycleGraph_adj_iff W.outerCycle W.houter_len W.houter_nodup]
  simp only [SimpleGraph.sup_adj, singleEdgeGraph_adj_iff huv, singleEdgeGraph_adj_iff hvw,
    singleEdgeGraph_adj_iff hwu]
  have hlen3 : W.outerCycle.length = 3 := by rw [houter]; rfl
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    have h0 : W.outerCycle.get ⟨0, by omega⟩ = u := by simp [List.get_eq_getElem, houter]
    have h1 : W.outerCycle.get ⟨1, by omega⟩ = v := by simp [List.get_eq_getElem, houter]
    have h2 : W.outerCycle.get ⟨2, by omega⟩ = w := by simp [List.get_eq_getElem, houter]
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have hn : cycNext W.houter_len ⟨0, hk⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [cycNext, hlen3])
      rw [hn, h0, h1] at h; exact Or.inl (Or.inl h)
    · have hn : cycNext W.houter_len ⟨1, hk⟩ = ⟨2, by omega⟩ := Fin.ext (by simp [cycNext, hlen3])
      rw [hn, h1, h2] at h; exact Or.inl (Or.inr h)
    · have hn : cycNext W.houter_len ⟨2, hk⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [cycNext, hlen3])
      rw [hn, h2, h0] at h; exact Or.inr h
  · rintro ((h | h) | h)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have hn : cycNext W.houter_len ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [cycNext, hlen3])
      rw [hn]; simpa [List.get_eq_getElem, houter] using h
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have hn : cycNext W.houter_len ⟨1, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by simp [cycNext, hlen3])
      rw [hn]; simpa [List.get_eq_getElem, houter] using h
    · refine ⟨⟨2, by omega⟩, ?_⟩
      have hn : cycNext W.houter_len ⟨2, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [cycNext, hlen3])
      rw [hn]; simpa [List.get_eq_getElem, houter] using h

omit [Fintype V] [DecidableEq V] in
private lemma singleEdgeGraph_disjoint {α : Type*} {a b c d : α} (hne : s(a, b) ≠ s(c, d)) :
    Disjoint (singleEdgeGraph a b) (singleEdgeGraph c d) := by
  rw [disjoint_iff_inf_le]
  intro x y ⟨h1, h2⟩
  exact hne ((Sym2.eq_iff.mpr h1.2).symm.trans (Sym2.eq_iff.mpr h2.2))

omit [Fintype V] in
/-- Universal `ExtendableStellation` builder for a single triangle `{u, v, w}` with inner face `f`,
where `u-v, f-u, f-v ∈ A`, `f-w ∈ B`, and each of `v-w`, `w-u` is placed in `A` or `B` according
to `vwInA`, `wuInA`. Covers Base_K3, Case 1.4.1, Case 2.1, Case 2.2.1, and Case 2.2.2! -/
lemma extendableStellation_singleTri {u v w : V} {f : Tri V}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hf : f.1 = {u, v, w})
    (vwInA wuInA : Bool) :
    let Gtri := singleEdgeGraph u v ⊔ singleEdgeGraph v w ⊔ singleEdgeGraph w u
    let Atri := singleEdgeGraph (origVert u) (origVert v) ⊔
      triangleCap (origVert u) (origVert v) (fVert f) ⊔
      (if vwInA then singleEdgeGraph (origVert v) (origVert w) else ⊥) ⊔
      (if wuInA then singleEdgeGraph (origVert w) (origVert u) else ⊥)
    let Btri := singleEdgeGraph (origVert w) (fVert f) ⊔
      (if vwInA then ⊥ else singleEdgeGraph (origVert v) (origVert w)) ⊔
      (if wuInA then ⊥ else singleEdgeGraph (origVert w) (origVert u))
    ExtendableStellation Gtri {u, v, w} {f} Atri Btri := by
  intro Gtri Atri Btri
  have huv' : origVert u ≠ origVert v := fun h => huv (Sum.inl.inj h)
  have hvw' : origVert v ≠ origVert w := fun h => hvw (Sum.inl.inj h)
  have hwu' : origVert w ≠ origVert u := fun h => hwu (Sum.inl.inj h)
  have hfu' : origVert u ≠ fVert f := Sum.inl_ne_inr
  have hfv' : origVert v ≠ fVert f := Sum.inl_ne_inr
  have hfw' : origVert w ≠ fVert f := Sum.inl_ne_inr
  have hne_s : ∀ {a b c d : StellVert V}, (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) → s(a, b) ≠ s(c, d) := by
    intro a b c d h heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 rfl
    · exact h2 rfl
    · exact h2 rfl
    · exact h1 rfl
  have hd_uv_wf : Disjoint (singleEdgeGraph (origVert u) (origVert v)) (singleEdgeGraph (origVert w) (fVert f)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inl ⟨hwu'.symm, hfu'⟩))
  have hd_uf_wf : Disjoint (singleEdgeGraph (origVert u) (fVert f)) (singleEdgeGraph (origVert w) (fVert f)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inl ⟨hwu'.symm, hfu'⟩))
  have hd_vf_wf : Disjoint (singleEdgeGraph (origVert v) (fVert f)) (singleEdgeGraph (origVert w) (fVert f)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inl ⟨hvw', hfv'⟩))
  have hd_vw_wf : Disjoint (singleEdgeGraph (origVert v) (origVert w)) (singleEdgeGraph (origVert w) (fVert f)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inl ⟨hvw', hfv'⟩))
  have hd_wu_wf : Disjoint (singleEdgeGraph (origVert w) (origVert u)) (singleEdgeGraph (origVert w) (fVert f)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inr ⟨hwu'.symm, hfu'⟩))
  have hd_uv_vw : Disjoint (singleEdgeGraph (origVert u) (origVert v)) (singleEdgeGraph (origVert v) (origVert w)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inl ⟨huv', hwu'.symm⟩))
  have hd_uf_vw : Disjoint (singleEdgeGraph (origVert u) (fVert f)) (singleEdgeGraph (origVert v) (origVert w)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inl ⟨huv', hwu'.symm⟩))
  have hd_vf_vw : Disjoint (singleEdgeGraph (origVert v) (fVert f)) (singleEdgeGraph (origVert v) (origVert w)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inr ⟨hfv'.symm, hfw'.symm⟩))
  have hd_wu_vw : Disjoint (singleEdgeGraph (origVert w) (origVert u)) (singleEdgeGraph (origVert v) (origVert w)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inr ⟨huv', hwu'.symm⟩))
  have hd_uv_wu : Disjoint (singleEdgeGraph (origVert u) (origVert v)) (singleEdgeGraph (origVert w) (origVert u)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inr ⟨hvw', huv'.symm⟩))
  have hd_uf_wu : Disjoint (singleEdgeGraph (origVert u) (fVert f)) (singleEdgeGraph (origVert w) (origVert u)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inr ⟨hfw'.symm, hfu'.symm⟩))
  have hd_vf_wu : Disjoint (singleEdgeGraph (origVert v) (fVert f)) (singleEdgeGraph (origVert w) (origVert u)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inl ⟨hvw', huv'.symm⟩))
  have hd_vw_wu : Disjoint (singleEdgeGraph (origVert v) (origVert w)) (singleEdgeGraph (origVert w) (origVert u)) :=
    singleEdgeGraph_disjoint (hne_s (Or.inl ⟨hvw', huv'.symm⟩))
  have hdisj : Disjoint Atri Btri := by
    have hite_disj : ∀ (b : Bool) (E : SimpleGraph (StellVert V)),
        Disjoint (if b then E else ⊥) (if b then ⊥ else E) := fun b E => by
      cases b <;> simp
    have hite_left : ∀ (b : Bool) (E F : SimpleGraph (StellVert V)),
        Disjoint E F → Disjoint (if b then E else ⊥) F := fun b E F h => by
      cases b <;> simp [h]
    have hite_right : ∀ (b : Bool) (E F : SimpleGraph (StellVert V)),
        Disjoint E F → Disjoint E (if b then ⊥ else F) := fun b E F h => by
      cases b <;> simp [h]
    have hite_both : ∀ (b1 b2 : Bool) (E F : SimpleGraph (StellVert V)),
        Disjoint E F → Disjoint (if b1 then E else ⊥) (if b2 then ⊥ else F) := fun b1 b2 E F h => by
      cases b1 <;> cases b2 <;> simp [h]
    simp only [Atri, Btri, triangleCap, disjoint_sup_left, disjoint_sup_right,
      hd_uv_wf, hd_uf_wf, hd_vf_wf,
      hite_disj, hite_left _ _ _ hd_vw_wf, hite_left _ _ _ hd_wu_wf,
      hite_right _ _ _ hd_uv_vw, hite_right _ _ _ hd_uf_vw, hite_right _ _ _ hd_vf_vw,
      hite_right _ _ _ hd_uv_wu, hite_right _ _ _ hd_uf_wu, hite_right _ _ _ hd_vf_wu,
      hite_both _ _ _ _ hd_vw_wu, hite_both _ _ _ _ hd_wu_vw, and_self]
  have hpart : Atri ⊔ Btri = stellationGraph Gtri {f} := by
    have hvw_sup : (if vwInA then singleEdgeGraph (origVert v) (origVert w) else ⊥) ⊔
        (if vwInA then ⊥ else singleEdgeGraph (origVert v) (origVert w)) =
        singleEdgeGraph (origVert v) (origVert w) := by cases vwInA <;> simp
    have hwu_sup : (if wuInA then singleEdgeGraph (origVert w) (origVert u) else ⊥) ⊔
        (if wuInA then ⊥ else singleEdgeGraph (origVert w) (origVert u)) =
        singleEdgeGraph (origVert w) (origVert u) := by cases wuInA <;> simp
    have hall : Atri ⊔ Btri =
        singleEdgeGraph (origVert u) (origVert v) ⊔
        singleEdgeGraph (origVert v) (origVert w) ⊔
        singleEdgeGraph (origVert w) (origVert u) ⊔
        (singleEdgeGraph (origVert u) (fVert f) ⊔
         singleEdgeGraph (origVert v) (fVert f) ⊔
         singleEdgeGraph (origVert w) (fVert f)) := by
      calc Atri ⊔ Btri
          = (singleEdgeGraph (origVert u) (origVert v) ⊔ triangleCap (origVert u) (origVert v) (fVert f) ⊔
              singleEdgeGraph (origVert w) (fVert f)) ⊔
            ((if vwInA then singleEdgeGraph (origVert v) (origVert w) else ⊥) ⊔
              (if vwInA then ⊥ else singleEdgeGraph (origVert v) (origVert w))) ⊔
            ((if wuInA then singleEdgeGraph (origVert w) (origVert u) else ⊥) ⊔
              (if wuInA then ⊥ else singleEdgeGraph (origVert w) (origVert u))) := by
              simp only [Atri, Btri]; ac_rfl
        _ = _ := by rw [hvw_sup, hwu_sup]; simp only [triangleCap]; ac_rfl
    rw [hall]
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        simp only [SimpleGraph.sup_adj, stellationGraph_adj_orig_orig, Gtri,
          singleEdgeGraph_adj_iff huv', singleEdgeGraph_adj_iff hvw', singleEdgeGraph_adj_iff hwu',
          singleEdgeGraph_adj_iff hfu', singleEdgeGraph_adj_iff hfv', singleEdgeGraph_adj_iff hfw',
          singleEdgeGraph_adj_iff huv, singleEdgeGraph_adj_iff hvw, singleEdgeGraph_adj_iff hwu,
          Sum.inl.injEq, reduceCtorEq, and_false, false_and, or_false]
      | inr t =>
        simp only [SimpleGraph.sup_adj, stellationGraph_adj_orig_f, Finset.mem_singleton,
          singleEdgeGraph_adj_iff huv', singleEdgeGraph_adj_iff hvw', singleEdgeGraph_adj_iff hwu',
          singleEdgeGraph_adj_iff hfu', singleEdgeGraph_adj_iff hfv', singleEdgeGraph_adj_iff hfw',
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, false_or]
        constructor
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> simp [hf]
        · rintro ⟨rfl, ha⟩; rw [hf] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr ⟨rfl, rfl⟩
    | inr t =>
      cases y with
      | inl b =>
        simp only [SimpleGraph.sup_adj, stellationGraph_adj_f_orig, Finset.mem_singleton,
          singleEdgeGraph_adj_iff huv', singleEdgeGraph_adj_iff hvw', singleEdgeGraph_adj_iff hwu',
          singleEdgeGraph_adj_iff hfu', singleEdgeGraph_adj_iff hfv', singleEdgeGraph_adj_iff hfw',
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and, or_false, false_or]
        constructor
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> simp [hf]
        · rintro ⟨rfl, hb⟩; rw [hf] at hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr ⟨rfl, rfl⟩
      | inr t' =>
        simp only [SimpleGraph.sup_adj, stellationGraph_adj_f_f,
          singleEdgeGraph_adj_iff huv', singleEdgeGraph_adj_iff hvw', singleEdgeGraph_adj_iff hwu',
          singleEdgeGraph_adj_iff hfu', singleEdgeGraph_adj_iff hfv', singleEdgeGraph_adj_iff hfw',
          reduceCtorEq, and_false, false_and, or_self]
  have hsupp_stell : SupportedOn (stellationGraph Gtri {f}) (stellVerts ({u, v, w} : Finset V) {f} : Set (StellVert V)) := by
    apply stellationGraph_supportedOn
    · intro a b hab
      simp only [Gtri, SimpleGraph.sup_adj, singleEdgeGraph_adj_iff huv, singleEdgeGraph_adj_iff hvw,
        singleEdgeGraph_adj_iff hwu] at hab
      rcases hab with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp
    · intro t ht; rw [Finset.mem_singleton.mp ht, hf]
  refine ⟨hdisj, hpart,
    fun a b h => hsupp_stell (hpart ▸ Or.inl h),
    fun a b h => hsupp_stell (hpart ▸ Or.inr h), ?_⟩
  intro t ht
  rw [Finset.mem_singleton.mp ht]
  refine ⟨u, v, w, hf, huv, hvw, hwu, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Or.inl (Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj hfu').symm)))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (singleEdgeGraph_self_adj hfv').symm)))
  · exact Or.inl (Or.inl (singleEdgeGraph_self_adj hfw').symm)
  · exact Or.inl (Or.inl (Or.inl (singleEdgeGraph_self_adj huv')))

namespace Prop14Preconds

variable {T_cur : WTriangulation V} {a_path b_path c_path d_path : List V} {x y : ℕ}
  (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)

include pre

lemma outer_len :
    T_cur.outerCycle.length =
      1 + (d_path.length - x) + (a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1) := by
  rw [pre.houter]
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len
  have hx := pre.hx; have hy := pre.hy
  simp [List.length_append, List.length_reverse, List.length_dropLast, List.length_drop]
  omega

/-- Index of `a_path[0]` in `T_cur.outerCycle` (always `0`). -/
def idxA0 : Fin T_cur.outerCycle.length :=
  ⟨0, by have := pre.outer_len; omega⟩

/-- Index of `d_path[k]` (`x ≤ k < d_path.length`) in `T_cur.outerCycle`: `d_path.length - k`. -/
def idxD (k : ℕ) (hkx : x ≤ k) (hk : k < d_path.length) : Fin T_cur.outerCycle.length :=
  ⟨d_path.length - k, by have := pre.outer_len; omega⟩

/-- Index of `a_path[i]` (`y ≤ i < a_path.length`) in `T_cur.outerCycle`. -/
def idxA (i : ℕ) (hiy : y ≤ i) (hi : i < a_path.length) : Fin T_cur.outerCycle.length :=
  ⟨1 + (d_path.length - x) + (i - y), by
    have := pre.outer_len; have := pre.hb_len; have := pre.hc_len; omega⟩

/-- Index of `b_path[j]` (`0 ≤ j < b_path.length`) in `T_cur.outerCycle`. -/
def idxB (j : ℕ) (hj : j < b_path.length) : Fin T_cur.outerCycle.length :=
  ⟨1 + (d_path.length - x) + (a_path.length - 1 - y) + j, by
    have := pre.outer_len; have := pre.hc_len; omega⟩

/-- Index of `c_path[k]` (`0 ≤ k < c_path.length`) in `T_cur.outerCycle`. -/
def idxC (k : ℕ) (_hk : k < c_path.length) : Fin T_cur.outerCycle.length :=
  ⟨(1 + (d_path.length - x) + (a_path.length - 1 - y) + (b_path.length - 1) + k) % T_cur.outerCycle.length,
    Nat.mod_lt _ (by have := pre.outer_len; omega)⟩

lemma get_idxA0 : T_cur.outerCycle.get pre.idxA0 = a_path[0]'(by have := pre.ha_len; omega) := by
  simp only [idxA0, List.get_eq_getElem]
  conv_lhs => simp only [pre.houter]
  simp

lemma get_idxD (k : ℕ) (hkx : x ≤ k) (hk : k < d_path.length) :
    T_cur.outerCycle.get (pre.idxD k hkx hk) = d_path[k]'hk := by
  simp only [idxD, List.get_eq_getElem]
  conv_lhs => simp only [pre.houter]
  have hx := pre.hx
  rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega),
      List.getElem_reverse, List.getElem_drop]
  congr 1
  simp only [List.length_drop, List.length_singleton]
  omega

lemma get_idxA (i : ℕ) (hiy : y ≤ i) (hi : i < a_path.length) :
    T_cur.outerCycle.get (pre.idxA i hiy hi) = a_path[i]'hi := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len
  have hx := pre.hx; have hy := pre.hy
  simp only [idxA, List.get_eq_getElem]
  conv_lhs => simp only [pre.houter]
  by_cases hlt : i < a_path.length - 1
  · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_dropLast, List.getElem_drop]
    congr 1; simp; omega
  · have hi_eq : i = a_path.length - 1 := by omega
    rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_dropLast]
    simp_rw [show 1 + (d_path.length - x) + (i - y) -
      (([a_path[0]'(by omega)] ++ (d_path.drop x).reverse ++ (a_path.drop y).dropLast).length) = 0 by
        simp; omega]
    rw [← pre.hab_end]
    simp_rw [show a_path.length - 1 = i by omega]

lemma get_idxB (j : ℕ) (hj : j < b_path.length) :
    T_cur.outerCycle.get (pre.idxB j hj) = b_path[j]'hj := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len
  have hx := pre.hx; have hy := pre.hy
  simp only [idxB, List.get_eq_getElem]
  conv_lhs => simp only [pre.houter]
  by_cases hlt : j < b_path.length - 1
  · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_dropLast]
    congr 1; simp; omega
  · have hj_eq : j = b_path.length - 1 := by omega
    rw [List.getElem_append_right (by simp; omega), List.getElem_dropLast]
    simp_rw [show 1 + (d_path.length - x) + (a_path.length - 1 - y) + j -
      (([a_path[0]'(by omega)] ++ (d_path.drop x).reverse ++ (a_path.drop y).dropLast ++
        b_path.dropLast).length) = 0 by simp; omega]
    rw [← pre.hbc_end]
    simp_rw [show b_path.length - 1 = j by omega]

lemma get_idxC (k : ℕ) (hk : k < c_path.length) :
    T_cur.outerCycle.get (pre.idxC k hk) = c_path[k]'hk := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len
  have hx := pre.hx; have hy := pre.hy; have ho := pre.outer_len
  simp only [idxC, List.get_eq_getElem]
  by_cases hlt : k < c_path.length - 1
  · have hmod : (1 + (d_path.length - x) + (a_path.length - 1 - y) + (b_path.length - 1) + k) %
        T_cur.outerCycle.length =
        1 + (d_path.length - x) + (a_path.length - 1 - y) + (b_path.length - 1) + k :=
      Nat.mod_eq_of_lt (by omega)
    simp_rw [hmod]
    conv_lhs => simp only [pre.houter]
    rw [List.getElem_append_right (by simp; omega), List.getElem_dropLast]
    congr 1; simp; omega
  · have hk_eq : k = c_path.length - 1 := by omega
    have hmod : (1 + (d_path.length - x) + (a_path.length - 1 - y) + (b_path.length - 1) + k) %
        T_cur.outerCycle.length = 0 := by
      rw [show 1 + (d_path.length - x) + (a_path.length - 1 - y) + (b_path.length - 1) + k =
        T_cur.outerCycle.length by omega, Nat.mod_self]
    simp_rw [hmod]
    have h0 := pre.get_idxA0
    simp only [idxA0, List.get_eq_getElem] at h0
    rw [h0, ← pre.hca_end]
    simp_rw [show c_path.length - 1 = k by omega]

end Prop14Preconds

omit [Fintype V] [DecidableEq V] in
lemma HasTwoCompsSep.replace_right {α : Type*} {G : SimpleGraph α} {S : Set α} {x y y' : α}
    (h : HasTwoCompsSep G S x y) (hy' : y' ∈ S) (hr : G.Reachable y y') :
    HasTwoCompsSep G S x y' :=
  ⟨h.1, hy', fun hxy' => h.2.2.1 (hxy'.trans hr.symm),
    fun z hz => (h.2.2.2 z hz).imp id (fun hzy => hzy.trans hr)⟩

omit [Fintype V] [DecidableEq V] in
lemma HasTwoCompsSep.replace_left {α : Type*} {G : SimpleGraph α} {S : Set α} {x x' y : α}
    (h : HasTwoCompsSep G S x y) (hx' : x' ∈ S) (hr : G.Reachable x x') :
    HasTwoCompsSep G S x' y :=
  ⟨hx', h.2.1, fun hx'y => h.2.2.1 (hr.trans hx'y),
    fun z hz => (h.2.2.2 z hz).imp (fun hzx => hzx.trans hr) id⟩

omit [Fintype V] [DecidableEq V] in
lemma path_reachable {α : Type*} {G : SimpleGraph α} {P : List α}
    (hadj : ∀ (k : ℕ) (hk : k + 1 < P.length), G.Adj (P[k]'(by omega)) (P[k + 1]'hk))
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length) :
    G.Reachable (P[i]'hi) (P[j]'hj) := by
  have hfwd : ∀ (a b : ℕ) (hb : b < P.length) (hab : a ≤ b),
      G.Reachable (P[a]'(by omega)) (P[b]'hb) := by
    intro a b hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact Reachable.rfl
    | succ r ihr =>
      exact (ihr (by omega) (by omega)).trans (hadj (a + r) hb).reachable
  rcases le_total i j with hij | hji
  · exact hfwd i j hj hij
  · exact (hfwd j i hi hji).symm

/-- Underlying base graph of the `m`-triangle fan `cappedRimFan v e_nodes ef m`. -/
def cappedRimFanBase (v : V) (e_nodes : List V) : (m : ℕ) → m < e_nodes.length → SimpleGraph V
  | 0, h0 => singleEdgeGraph v (e_nodes[0]'h0)
  | m + 1, hm =>
    cappedRimFanBase v e_nodes m (by omega) ⊔
    singleEdgeGraph v (e_nodes[m + 1]'hm) ⊔
    singleEdgeGraph (e_nodes[m]'(by omega)) (e_nodes[m + 1]'hm)

def cappedRimFanBaseVerts (v : V) (e_nodes : List V) (m : ℕ) : Finset V :=
  insert v (e_nodes.take (m + 1)).toFinset

def cappedRimFanFaces (ef : List (Tri V)) (m : ℕ) : Finset (Tri V) :=
  (ef.take m).toFinset

omit [Fintype V] in
lemma cappedRimFanVerts_eq_stellVerts (v : V) (e_nodes : List V) (ef : List (Tri V))
    (m : ℕ) (hm : m < e_nodes.length) (hmf : m ≤ ef.length) :
    cappedRimFanVerts v e_nodes ef m =
      (stellVerts (cappedRimFanBaseVerts v e_nodes m) (cappedRimFanFaces ef m) : Set (StellVert V)) := by
  ext x
  cases x with
  | inl u =>
    simp only [cappedRimFanVerts, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      reduceCtorEq, and_false, exists_false, or_false, Finset.mem_coe, origVert_mem_stellVerts,
      cappedRimFanBaseVerts, Finset.mem_insert, List.mem_toFinset, List.mem_iff_getElem,
      List.length_take, List.getElem_take, Sum.inl.injEq]
    constructor
    · rintro (rfl | ⟨k, hk, hkm, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, by omega, rfl⟩
  | inr f =>
    simp only [cappedRimFanVerts, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      reduceCtorEq, and_false, exists_false, false_or, Finset.mem_coe, fVert_mem_stellVerts,
      cappedRimFanFaces, List.mem_toFinset, List.mem_iff_getElem, List.length_take,
      List.getElem_take, Sum.inr.injEq]
    constructor
    · rintro ⟨k, hk, hkm, rfl⟩; exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, by omega, rfl⟩

/-- `cappedRimFan v e_nodes ef m` and `pendantStar (origVert v) ef m` form an `ExtendableStellation`
of `cappedRimFanBase v e_nodes m` on `cappedRimFanBaseVerts` and `cappedRimFanFaces`! -/
lemma cappedRimFan_extendableStellation (v : V) (e_nodes : List V) (ef : List (Tri V))
    (he_nodup : e_nodes.Nodup) (hef_nodup : ef.Nodup) (hv_not_e : v ∉ e_nodes)
    (hef_tri : ∀ (k : ℕ) (hk : k < ef.length) (hk1 : k + 1 < e_nodes.length),
      (ef[k]'hk).1 = {e_nodes[k]'(by omega), e_nodes[k + 1]'hk1, v})
    (m : ℕ) (hm : m < e_nodes.length) (hmf : m ≤ ef.length) :
    ExtendableStellation (cappedRimFanBase v e_nodes m hm)
      (cappedRimFanBaseVerts v e_nodes m) (cappedRimFanFaces ef m)
      (cappedRimFan v e_nodes ef m hm hmf) (pendantStar (origVert v) ef m hmf) := by
  induction m with
  | zero =>
    have hne : v ≠ e_nodes[0]'hm := fun h => hv_not_e (h ▸ List.getElem_mem hm)
    have hne' : origVert v ≠ origVert (e_nodes[0]'hm) := fun h => hne (Sum.inl.inj h)
    have hV : cappedRimFanBaseVerts v e_nodes 0 = {v, e_nodes[0]'hm} := by
      ext u; simp only [cappedRimFanBaseVerts, Finset.mem_insert, Finset.mem_singleton,
        List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact Or.inl rfl
        · have hk0 : k = 0 := by omega
          subst hk0; exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨0, by omega, rfl⟩
    have hF : cappedRimFanFaces ef 0 = ∅ := by simp [cappedRimFanFaces]
    refine ⟨disjoint_bot_right, ?_, ?_, fun _ _ h => h.elim, fun f hf => by rw [hF] at hf; exact (Finset.notMem_empty f hf).elim⟩
    · ext x y
      simp only [cappedRimFan, pendantStar, sup_bot_eq, hF]
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          simp only [stellationGraph_adj_orig_orig, cappedRimFanBase,
            singleEdgeGraph_adj_iff hne', singleEdgeGraph_adj_iff hne, Sum.inl.injEq]
        | inr t => simp [singleEdgeGraph]
      | inr t =>
        cases y with
        | inl b => simp [singleEdgeGraph]
        | inr t' => simp [singleEdgeGraph]
    · rw [hV, hF]
      exact singleEdgeGraph_supportedOn (by simp) (by simp)
  | succ r ihr =>
    have ih := ihr (by omega) (by omega)
    let er := e_nodes[r]'(by omega)
    let er1 := e_nodes[r + 1]'hm
    let fr := ef[r]'(by omega)
    have her_ne_er1 : er ≠ er1 := fun h => by
      have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
        (h : e_nodes.get ⟨r, by omega⟩ = e_nodes.get ⟨r + 1, hm⟩))
      dsimp at hfin; omega
    have her1_ne_v : er1 ≠ v := fun h => hv_not_e (h ▸ List.getElem_mem hm)
    have hv_ne_er : v ≠ er := fun h => hv_not_e (h ▸ List.getElem_mem (by omega))
    have htri := extendableStellation_singleTri her_ne_er1 her1_ne_v hv_ne_er
      (hef_tri r (by omega) hm) true true
    -- Combine `ih` and `htri` via `ExtendableStellation.of_union`!
    have hG_eq : cappedRimFanBase v e_nodes r (by omega) ⊔
        (singleEdgeGraph er er1 ⊔ singleEdgeGraph er1 v ⊔ singleEdgeGraph v er) =
        cappedRimFanBase v e_nodes (r + 1) hm := by
      have hve_le : singleEdgeGraph v er ≤ cappedRimFanBase v e_nodes r (by omega) := by
        intro a b hab
        have hsp := (cappedRimFan_props v e_nodes ef he_nodup hef_nodup hv_not_e r (by omega) (by omega)).2.2.2.2.2.2.1 r (by omega) le_rfl
        have hle := ih.le_stellation_left hsp
        change (cappedRimFanBase v e_nodes r (by omega)).Adj v er at hle
        rcases hab.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hle
        · exact hle.symm
      rw [singleEdgeGraph_comm er1 v]
      calc cappedRimFanBase v e_nodes r (by omega) ⊔
            (singleEdgeGraph er er1 ⊔ singleEdgeGraph v er1 ⊔ singleEdgeGraph v er)
          = (cappedRimFanBase v e_nodes r (by omega) ⊔ singleEdgeGraph v er) ⊔
            singleEdgeGraph v er1 ⊔ singleEdgeGraph er er1 := by ac_rfl
        _ = cappedRimFanBase v e_nodes r (by omega) ⊔
            singleEdgeGraph v er1 ⊔ singleEdgeGraph er er1 := by rw [sup_eq_left.mpr hve_le]
        _ = cappedRimFanBase v e_nodes (r + 1) hm := rfl
    have hV_eq : cappedRimFanBaseVerts v e_nodes r ∪ {er, er1, v} =
        cappedRimFanBaseVerts v e_nodes (r + 1) := by
      ext u; simp only [cappedRimFanBaseVerts, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, List.mem_toFinset, List.mem_iff_getElem, List.length_take,
        List.getElem_take]
      constructor
      · rintro ((rfl | ⟨k, hk, rfl⟩) | (rfl | rfl | rfl))
        · exact Or.inl rfl
        · exact Or.inr ⟨k, by omega, rfl⟩
        · exact Or.inr ⟨r, by omega, rfl⟩
        · exact Or.inr ⟨r + 1, by omega, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · by_cases h : k = r + 1
          · subst h; exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)
    have hF_disj : Disjoint (cappedRimFanFaces ef r) {fr} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      simp only [cappedRimFanFaces, List.mem_toFinset, List.mem_iff_getElem, List.length_take,
        List.getElem_take] at hmem
      rcases hmem with ⟨k, hk, hEq⟩
      have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hef_nodup)
        (hEq : ef.get ⟨k, by omega⟩ = ef.get ⟨r, by omega⟩))
      dsimp at hfin; omega
    have hF_eq : cappedRimFanFaces ef r ∪ {fr} = cappedRimFanFaces ef (r + 1) := by
      ext t; simp only [cappedRimFanFaces, Finset.mem_union, Finset.mem_singleton,
        List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
      constructor
      · rintro (⟨k, hk, rfl⟩ | rfl)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨r, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases h : k = r
        · subst h; exact Or.inr rfl
        · exact Or.inl ⟨k, by omega, rfl⟩
    have hagree : ∀ a b : V, (cappedRimFanBase v e_nodes r (by omega)).Adj a b →
        (singleEdgeGraph er er1 ⊔ singleEdgeGraph er1 v ⊔ singleEdgeGraph v er).Adj a b →
        ((cappedRimFan v e_nodes ef r (by omega) (by omega)).Adj (origVert a) (origVert b) ↔
         (singleEdgeGraph (origVert er) (origVert er1) ⊔
          triangleCap (origVert er) (origVert er1) (fVert fr) ⊔
          singleEdgeGraph (origVert er1) (origVert v) ⊔
          singleEdgeGraph (origVert v) (origVert er)).Adj (origVert a) (origVert b)) := by
      intro a b h1 h2
      have hB0 : ¬ (pendantStar (origVert v) ef r (by omega)).Adj (origVert a) (origVert b) := by
        have hno : ∀ (n : ℕ) (hn : n ≤ ef.length), ¬ (pendantStar (origVert v) ef n hn).Adj (origVert a) (origVert b) := by
          intro n; induction n with
          | zero => intro _ h; exact h
          | succ q ihq =>
            intro hq h
            rcases h with h1' | h2'
            · exact ihq (by omega) h1'
            · rcases h2'.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Sum.inl_ne_inr h
        exact hno r (by omega)
      have hA1 : (cappedRimFan v e_nodes ef r (by omega) (by omega)).Adj (origVert a) (origVert b) :=
        (ih.adj_orig_iff_not_right h1).mpr hB0
      have hA2 : (singleEdgeGraph (origVert er) (origVert er1) ⊔
          triangleCap (origVert er) (origVert er1) (fVert fr) ⊔
          singleEdgeGraph (origVert er1) (origVert v) ⊔
          singleEdgeGraph (origVert v) (origVert er)).Adj (origVert a) (origVert b) := by
        have hB2 : ¬ (singleEdgeGraph (origVert v) (fVert fr) ⊔ ⊥ ⊔ ⊥).Adj (origVert a) (origVert b) := by
          simp [singleEdgeGraph]
        exact (htri.adj_orig_iff_not_right h2).mpr hB2
      exact ⟨fun _ => hA2, fun _ => hA1⟩
    have hcomb := ih.of_union htri hG_eq hV_eq hF_disj hF_eq (by
      intro a b h1 h2
      simpa only [↓reduceIte] using hagree a b h1 h2)
    have hA_eq : cappedRimFan v e_nodes ef r (by omega) (by omega) ⊔
        (singleEdgeGraph (origVert er) (origVert er1) ⊔
         triangleCap (origVert er) (origVert er1) (fVert fr) ⊔
         singleEdgeGraph (origVert er1) (origVert v) ⊔
         singleEdgeGraph (origVert v) (origVert er)) =
        cappedRimFan v e_nodes ef (r + 1) hm hmf := by
      have hve_le : singleEdgeGraph (origVert v) (origVert er) ≤
          cappedRimFan v e_nodes ef r (by omega) (by omega) := by
        intro x y hxy
        have hsp := (cappedRimFan_props v e_nodes ef he_nodup hef_nodup hv_not_e r (by omega) (by omega)).2.2.2.2.2.2.1 r (by omega) le_rfl
        rcases hxy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hsp
        · exact hsp.symm
      simp only [cappedRimFan, er, er1, fr, triangleCap]
      rw [singleEdgeGraph_comm (origVert e_nodes[r + 1]) (origVert v)]
      calc cappedRimFan v e_nodes ef r (by omega) (by omega) ⊔
            (singleEdgeGraph (origVert e_nodes[r]) (origVert e_nodes[r + 1]) ⊔
              (singleEdgeGraph (origVert e_nodes[r]) (fVert ef[r]) ⊔
                singleEdgeGraph (origVert e_nodes[r + 1]) (fVert ef[r])) ⊔
              singleEdgeGraph (origVert v) (origVert e_nodes[r + 1]) ⊔
              singleEdgeGraph (origVert v) (origVert e_nodes[r]))
          = (cappedRimFan v e_nodes ef r (by omega) (by omega) ⊔
              singleEdgeGraph (origVert v) (origVert e_nodes[r])) ⊔
            (singleEdgeGraph (origVert v) (origVert e_nodes[r + 1]) ⊔
              singleEdgeGraph (origVert e_nodes[r]) (origVert e_nodes[r + 1])) ⊔
            (singleEdgeGraph (origVert e_nodes[r]) (fVert ef[r]) ⊔
              singleEdgeGraph (origVert e_nodes[r + 1]) (fVert ef[r])) := by ac_rfl
        _ = _ := by rw [sup_eq_left.mpr hve_le]
    have hB_eq : pendantStar (origVert v) ef r (by omega) ⊔
        (singleEdgeGraph (origVert v) (fVert fr) ⊔ ⊥ ⊔ ⊥) =
        pendantStar (origVert v) ef (r + 1) hmf := by
      simp [pendantStar, fr]
    simp only [↓reduceIte] at hcomb
    change ExtendableStellation _ _ _
      (cappedRimFan v e_nodes ef r (by omega) (by omega) ⊔
        (singleEdgeGraph (origVert er) (origVert er1) ⊔
          triangleCap (origVert er) (origVert er1) (fVert fr) ⊔
          singleEdgeGraph (origVert er1) (origVert v) ⊔
          singleEdgeGraph (origVert v) (origVert er)))
      (pendantStar (origVert v) ef r (by omega) ⊔
        (singleEdgeGraph (origVert v) (fVert fr) ⊔ ⊥ ⊔ ⊥)) at hcomb
    rwa [hA_eq, hB_eq] at hcomb

end SharedHelpers

end

end OuterplanarPartition
