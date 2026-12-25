import OuterplanarPartition.Property17

/-!
# Gonçalves's Theorem: Every Finite Simple Planar Graph Has Outerthickness at Most 2

This module proves Daniel Gonçalves's theorem (STOC 2005 / JCTB 2008):

> **Theorem (`planar_outerthickness_le_two`)**: Every finite simple planar graph `G = (V, E)`
> (admitting a finite genus-0 combinatorial map embedding `IsPlanar G`) admits an edge
> bipartition `G = A ⊔ B` (`Disjoint A B`) such that both `A` and `B` are outerplanar
> (`IsOuterplanar A ∧ IsOuterplanar B`).

All definitions and proofs are 100% combinatorial (finite genus-0 combinatorial maps with
Euler characteristic `|V| - |E| + |F| = 2`, cyclic non-crossing outerplanarity, and
combinatorial cycle-unzipping), with zero `sorry`, zero `admit`, and zero custom axioms.
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite `PlanarTriangulation V` admits an edge bipartition into two outerplanar
subgraphs (obtained by stripping the f-vertices from the extendable stellation given by
`property_17`). -/
theorem planarTriangulation_outerthickness_le_two (T : PlanarTriangulation V) :
    ∃ A B : SimpleGraph V, Disjoint A B ∧ A ⊔ B = T.G ∧ IsOuterplanar A ∧ IsOuterplanar B := by
  obtain ⟨As, Bs, h17⟩ := property_17 T
  refine ⟨stripFVerts As, stripFVerts Bs,
    stripFVerts_disjoint h17.hext.hdisj, ?_,
    h17.hA_cog.1.stripFVerts, h17.hB_cog.1.stripFVerts⟩
  rw [← stripFVerts_sup, h17.hext.hpart, stripFVerts_stellation]

/-- **Daniel Gonçalves's Theorem (STOC 2005)**:
Every finite simple planar graph `G` admits an edge bipartition `G = A ⊔ B` (`Disjoint A B`)
such that both `A` and `B` are outerplanar. -/
theorem planar_outerthickness_le_two (G : SimpleGraph V) (hG : IsPlanar G) :
    ∃ A B : SimpleGraph V, Disjoint A B ∧ A ⊔ B = G ∧ IsOuterplanar A ∧ IsOuterplanar B := by
  by_cases hcard : 3 ≤ Fintype.card V
  · obtain ⟨T, _, hle⟩ := triangulatePlanarMap hcard hG
    obtain ⟨AT, BT, hdisj, hsup, hA_op, hB_op⟩ := planarTriangulation_outerthickness_le_two T
    refine ⟨AT ⊓ G, BT ⊓ G, ?_, ?_, hA_op.mono inf_le_left, hB_op.mono inf_le_left⟩
    · rw [disjoint_iff_inf_le] at hdisj ⊢
      intro u v ⟨⟨hA, _⟩, ⟨hB, _⟩⟩
      exact hdisj ⟨hA, hB⟩
    · rw [← inf_sup_right, hsup, inf_eq_right.mpr hle]
  · exact ⟨G, ⊥, disjoint_bot_right, sup_bot_eq G,
      isOuterplanar_of_card_le_three G (by omega), isOuterplanar_bot⟩

end

end OuterplanarPartition
