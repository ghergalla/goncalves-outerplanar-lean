import OuterplanarPartition.Prop13_14Defs

/-!
# Property 13 Case Proofs (`Base_K3`, `Case_1.1`, `Case_1.2`, `Case_1.3`, `Case_1.4.1`, `Case_1.4.2`)

Each inductive case of Gonçalves's Property 13 is proved as a standalone theorem taking the strong
induction hypotheses (`ih13`, and for Case 1.4 also `ih14`) as arguments.
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper packaging an opaque rotated `WTriangulation` so `whnf` never unfolds `rotateOuter`. -/
private lemma exists_rotateOuter (W : WTriangulation V) (k : ℕ) :
    ∃ T : WTriangulation V,
      T.verts = W.verts ∧ T.G = W.G ∧ T.innerFaces = W.innerFaces ∧ T.numEdges = W.numEdges ∧
      T.outerCycle.length = W.outerCycle.length ∧
      (∀ (m : ℕ) (hm : m < T.outerCycle.length),
        T.outerCycle[m]'hm =
        W.outerCycle[(k + m) % W.outerCycle.length]'(Nat.mod_lt _ (by have := W.houter_len; omega))) :=
  ⟨W.rotateOuter k, W.rotateOuter_verts k, W.rotateOuter_G k, W.rotateOuter_innerFaces k,
    W.rotateOuter_numEdges k, W.rotateOuter_outerCycle_length k,
    fun m hm => W.rotateOuter_outerCycle_getElem k m hm⟩

/-- Helper packaging an opaque mirrored+rotated `WTriangulation`. -/
private lemma exists_mirror_rotateOuter (W : WTriangulation V) (k : ℕ) :
    ∃ T : WTriangulation V,
      T.verts = W.verts ∧ T.G = W.G ∧ T.innerFaces = W.innerFaces ∧ T.numEdges = W.numEdges ∧
      T.outerCycle.length = W.outerCycle.length ∧
      (∀ (m : ℕ) (hm : m < T.outerCycle.length),
        T.outerCycle[m]'hm =
        W.outerCycle[W.outerCycle.length - 1 - ((k + m) % W.outerCycle.length)]'(by
          have hlt := Nat.mod_lt (k + m) (by have := W.houter_len; omega : 0 < W.outerCycle.length)
          omega)) := by
  refine ⟨W.mirror.rotateOuter k,
    by rw [WTriangulation.rotateOuter_verts, WTriangulation.mirror_verts],
    by rw [WTriangulation.rotateOuter_G, WTriangulation.mirror_G],
    by rw [WTriangulation.rotateOuter_innerFaces, WTriangulation.mirror_innerFaces],
    by rw [WTriangulation.rotateOuter_numEdges, WTriangulation.mirror_numEdges],
    by rw [WTriangulation.rotateOuter_outerCycle_length, WTriangulation.mirror_outerCycle, List.length_reverse],
    fun m hm => ?_⟩
  rw [WTriangulation.rotateOuter_outerCycle_getElem]
  simp only [WTriangulation.mirror_outerCycle, List.getElem_reverse, List.length_reverse]

/-! ### Base Case `Base_K3` (`W.numEdges = 3`) -/

theorem prop13_base_K3 (W : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path) (hm : W.numEdges = 3) :
    ∃ A B : SimpleGraph (StellVert V), Property13Inv W a_path b_path c_path tb A B := by
  obtain ⟨hlen3, _, _, ht3, hfaces⟩ := W.K3_props hm
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len
  have ho := tb.outer_len
  have ha2 : a_path.length = 2 := by omega
  have hb2 : b_path.length = 2 := by omega
  have hc2 : c_path.length = 2 := by omega
  let a1 := a_path[0]'(by omega)
  let b1 := b_path[0]'(by omega)
  let c1 := c_path[0]'(by omega)
  have ha1_eq : a_path[1]'(by omega) = b1 := by
    have h := tb.hab_end; simp_rw [show a_path.length - 1 = 1 by omega] at h; exact h
  have hb1_eq : b_path[1]'(by omega) = c1 := by
    have h := tb.hbc_end; simp_rw [show b_path.length - 1 = 1 by omega] at h; exact h
  have hc1_eq : c_path[1]'(by omega) = a1 := by
    have h := tb.hca_end; simp_rw [show c_path.length - 1 = 1 by omega] at h; exact h
  have houter3 : W.outerCycle = [a1, b1, c1] := by
    apply List.ext_getElem (by simp [hlen3])
    intro m hm' _
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · have := tb.get_idxA 0 (by omega); simpa [IsThreeBoundary.idxA, List.get_eq_getElem, a1] using this
    · have := tb.get_idxB 0 (by omega)
      simpa [IsThreeBoundary.idxB, List.get_eq_getElem, ha2, b1] using this
    · have := tb.get_idxC 0 (by omega)
      simpa [IsThreeBoundary.idxC, List.get_eq_getElem, ha2, hb2, hlen3, c1] using this
  let f : Tri V := ⟨W.outerCycle.toFinset, ht3⟩
  have hf_mem : f ∈ W.innerFaces := by rw [hfaces]; exact Finset.mem_singleton_self f
  have hf_eq : f.1 = {a1, b1, c1} := by change W.outerCycle.toFinset = _; rw [houter3]; ext x; simp
  obtain ⟨_, hverts_eq, hfaces_eq, hG_eq⟩ := W.K3_of_innerFace_eq_outer houter3 hf_mem hf_eq
  have hab : a1 ≠ b1 := by
    have hn := W.houter_nodup; rw [houter3] at hn; simp at hn; exact hn.1.1
  have hbc : b1 ≠ c1 := by
    have hn := W.houter_nodup; rw [houter3] at hn; simp at hn; exact hn.2
  have hca : c1 ≠ a1 := by
    have hn := W.houter_nodup; rw [houter3] at hn; simp at hn; exact Ne.symm hn.1.2
  have hab' : origVert a1 ≠ origVert b1 := fun h => hab (Sum.inl.inj h)
  have hbc' : origVert b1 ≠ origVert c1 := fun h => hbc (Sum.inl.inj h)
  have hca' : origVert c1 ≠ origVert a1 := fun h => hca (Sum.inl.inj h)
  have hfc' : origVert c1 ≠ fVert f := Sum.inl_ne_inr
  let A : SimpleGraph (StellVert V) :=
    singleEdgeGraph (origVert a1) (origVert b1) ⊔
    triangleCap (origVert a1) (origVert b1) (fVert f) ⊔
    singleEdgeGraph (origVert b1) (origVert c1)
  let B : SimpleGraph (StellVert V) :=
    singleEdgeGraph (origVert c1) (fVert f) ⊔
    singleEdgeGraph (origVert c1) (origVert a1)
  refine ⟨A, B, ?_⟩
  have hext : ExtendableStellation W.G W.verts W.innerFaces A B := by
    rw [hG_eq, hverts_eq, hfaces_eq]
    have htri := extendableStellation_singleTri hab hbc hca hf_eq true false
    simpa only [↓reduceIte, Bool.false_eq_true, sup_bot_eq, bot_sup_eq] using htri
  have hS_eq : (stellVerts W.verts W.innerFaces : Set (StellVert V)) =
      {origVert a1, origVert b1, origVert c1, fVert f} := by
    rw [hverts_eq, hfaces_eq]; ext x; cases x <;> simp [stellVerts]
  have h0_cog : IsCOG (singleEdgeGraph (origVert a1) (origVert b1)) := singleEdge_isCOG hab'
  have h0_br : IsCOGBridge (singleEdgeGraph (origVert a1) (origVert b1)) (origVert a1) (origVert b1) :=
    singleEdge_isCOGBridge hab'
  have h0_supp : SupportedOn (singleEdgeGraph (origVert a1) (origVert b1)) {origVert a1, origVert b1} :=
    singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl)
  have hf_not0 : fVert f ∉ ({origVert a1, origVert b1} : Set (StellVert V)) := by simp
  have h1 := h0_cog.attachTriangle_cap h0_supp h0_br.isSide hf_not0
  let A1 := singleEdgeGraph (origVert a1) (origVert b1) ⊔ triangleCap (origVert a1) (origVert b1) (fVert f)
  let S1 : Set (StellVert V) := {origVert a1, origVert b1, fVert f}
  have hA1_supp : SupportedOn A1 S1 := fun x y h => by
    rcases h with h | h
    · exact singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr (Or.inl rfl)) h
    · exact triangleCap_supportedOn (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h
  have hc_not1 : origVert c1 ∉ S1 := by
    simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
    rintro (h | h)
    · exact hca h
    · exact hbc h.symm
  have h2 := h1.1.attachPendantEdge hA1_supp (Or.inr (Or.inl rfl)) hc_not1
  have hA_conn : ConnectedOn A (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [hS_eq]
    have h1a : A.Adj (origVert a1) (origVert b1) := Or.inl (Or.inl (singleEdgeGraph_self_adj hab'))
    have h1b : A.Adj (origVert b1) (origVert c1) := Or.inr (singleEdgeGraph_self_adj hbc')
    have h1f : A.Adj (origVert a1) (fVert f) := Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj Sum.inl_ne_inr)))
    refine ⟨⟨origVert a1, Or.inl rfl⟩, fun x hx y hy => ?_⟩
    have hr : ∀ z ∈ ({origVert a1, origVert b1, origVert c1, fVert f} : Set (StellVert V)),
        A.Reachable (origVert a1) z := by
      rintro z (rfl | rfl | rfl | rfl)
      · exact Reachable.rfl
      · exact h1a.reachable
      · exact h1a.reachable.trans h1b.reachable
      · exact h1f.reachable
    exact (hr x hx).symm.trans (hr y hy)
  have hB0_cog : IsCOG (singleEdgeGraph (origVert c1) (fVert f)) := singleEdge_isCOG hfc'
  have hB0_supp : SupportedOn (singleEdgeGraph (origVert c1) (fVert f)) {origVert c1, fVert f} :=
    singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl)
  have ha_notB0 : origVert a1 ∉ ({origVert c1, fVert f} : Set (StellVert V)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
    exact fun h => hca h.symm
  have hB1 := hB0_cog.attachPendantEdge hB0_supp (Or.inl rfl) ha_notB0
  have hB_not_reach : ¬ B.Reachable (origVert b1) (origVert c1) := by
    intro ⟨p⟩
    have hwalk : ∀ {x y : StellVert V}, B.Walk x y → x = origVert b1 → y = origVert b1 := by
      intro x y q hx
      cases q with
      | nil => exact hx
      | cons h _ =>
        exfalso; subst hx
        rcases h with h1' | h2'
        · rcases h1'.2 with ⟨h', _⟩ | ⟨h', _⟩
          · exact hbc (Sum.inl.inj h')
          · exact Sum.inl_ne_inr h'
        · rcases h2'.2 with ⟨h', _⟩ | ⟨h', _⟩
          · exact hbc (Sum.inl.inj h')
          · exact hab (Sum.inl.inj h').symm
    exact hbc (Sum.inl.inj (hwalk p rfl)).symm
  have hB_2comp : HasTwoCompsSep B (stellVerts W.verts W.innerFaces : Set (StellVert V))
      (origVert (b_path[0]'(by omega))) (origVert (b_path[b_path.length - 1]'(by omega))) := by
    rw [hS_eq, show b_path[b_path.length - 1]'(by omega) = c1 by
      simp_rw [show b_path.length - 1 = 1 by omega]; exact hb1_eq]
    refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), hB_not_reach, ?_⟩
    rintro z (rfl | rfl | rfl | rfl)
    · exact Or.inr (SimpleGraph.Adj.reachable (show B.Adj (origVert a1) (origVert c1) from
        Or.inr (singleEdgeGraph_self_adj hca').symm))
    · exact Or.inl Reachable.rfl
    · exact Or.inr Reachable.rfl
    · exact Or.inr (SimpleGraph.Adj.reachable (show B.Adj (fVert f) (origVert c1) from
        Or.inl (singleEdgeGraph_self_adj hfc').symm))
  refine ⟨hext, h2.1, hB1.1, hA_conn, hB_2comp, ?_, ?_, ?_, ?_⟩
  · rw [ha1_eq]; exact h2.2.2.1 _ _ (h1.2.2.2.2.2 h0_br)
  · intro i hi hi1; omega
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    change IsCOGBridge A (origVert b1) (origVert (b_path[1]'hj))
    rw [hb1_eq]; exact h2.2.1
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    change IsCOGBridge B (origVert c1) (origVert (c_path[1]'hk))
    rw [hc1_eq]; exact hB1.2.1

/-! ### Case 1.1: Chord `a_1 b_j` (`1 ≤ j < q - 1`) -/

theorem prop13_case_11 (W : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (j : ℕ) (hj1 : 1 ≤ j) (hj : j + 1 < b_path.length)
    (hadj : W.G.Adj (a_path[0]'(by have := tb.ha_len; omega)) (b_path[j]'(by omega)))
    (ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
      (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < W.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B) :
    ∃ A B : SimpleGraph (StellVert V), Property13Inv W a_path b_path c_path tb A B := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len
  have ho := tb.outer_len
  let p := a_path.length; let q := b_path.length; let r := c_path.length
  let a1 := a_path[0]'(by omega)
  let bj := b_path[j]'(by omega)
  let iu := tb.idxA 0 (by omega)
  let iv := tb.idxB j (by omega)
  have hiu_get : W.outerCycle.get iu = a1 := tb.get_idxA 0 (by omega)
  have hiv_get : W.outerCycle.get iv = bj := tb.get_idxB j (by omega)
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp [iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB] at this; omega
  have hn1 : cycNext W.houter_len iu ≠ iv := fun h => by
    have := congrArg Fin.val h
    simp only [cycNext, iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB, Nat.zero_add] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hn2 : cycNext W.houter_len iv ≠ iu := fun h => by
    have := congrArg Fin.val h
    simp only [cycNext, iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨W1, W2, hW1_outer, hW2_outer, hW1_le, hW2_le, hsup, hinf, hverts_union, hverts_inter,
    hfaces_disj, hfaces_union, hW1_lt, hW2_lt⟩ :=
    W.splitAlongChord iu iv hne (by rw [hiu_get, hiv_get]; exact hadj) hn1 hn2
  -- `T2 := W1` (CCW): `a2' = a_path`, `b2' = b_path.take (j + 1)`, `c2' = [bj, a1]`
  let a2' := a_path
  let b2' := b_path.take (j + 1)
  let c2' := [bj, a1]
  have hd_uv : outerDist iu iv = (p - 1) + j := by
    unfold outerDist
    simp only [iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hW1_outer' : W1.outerCycle = a2'.dropLast ++ b2'.dropLast ++ c2'.dropLast := by
    rw [hW1_outer]
    apply List.ext_getElem
    · simp only [W.outerArc_length, hd_uv, List.length_append, List.length_dropLast,
        List.length_take, a2', b2', c2', List.length_cons, List.length_nil]; omega
    · intro m hm1 hm2
      rw [W.outerArc_getElem]
      have hm_lt : m < p - 1 + j + 1 := by simpa [W.outerArc_length, hd_uv] using hm1
      have hidx_eq : (iu.val + m) % W.outerCycle.length = m := by
        simp only [iu, IsThreeBoundary.idxA, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hget : W.outerCycle.get ⟨(iu.val + m) % W.outerCycle.length,
          Nat.mod_lt _ (by omega)⟩ = W.outerCycle[m]'(by omega) := by
        simp only [List.get_eq_getElem]; congr 1
      rw [hget]
      by_cases h1 : m < p - 1
      · rw [List.getElem_append_left (by simp [a2', b2']; omega),
            List.getElem_append_left (by simp [a2']; omega), List.getElem_dropLast]
        have := tb.get_idxA m (by omega); simpa [IsThreeBoundary.idxA, List.get_eq_getElem] using this
      · by_cases h2 : m < p - 1 + j
        · rw [List.getElem_append_left (by simp [a2', b2']; omega),
              List.getElem_append_right (by simp [a2']; omega), List.getElem_dropLast, List.getElem_take]
          have hgetB := tb.get_idxB (m - (p - 1)) (by omega)
          simp only [IsThreeBoundary.idxB, List.get_eq_getElem] at hgetB
          simp_rw [show a_path.length - 1 + (m - (p - 1)) = m by omega] at hgetB
          simpa [a2', List.length_dropLast] using hgetB
        · have hm_eq : m = p - 1 + j := by omega
          rw [List.getElem_append_right (by simp [a2', b2']; omega)]
          simp_rw [show m - (a2'.dropLast ++ b2'.dropLast).length = 0 by simp [a2', b2']; omega]
          have hgetB := tb.get_idxB j (by omega)
          simp only [IsThreeBoundary.idxB, List.get_eq_getElem] at hgetB
          simpa [c2', hm_eq, bj] using hgetB
  have tb2 : IsThreeBoundary W1 a2' b2' c2' :=
    { ha_len := ha
      hb_len := by simp [b2']; omega
      hc_len := by simp [c2']
      hab_end := by simp [a2', b2', tb.hab_end]
      hbc_end := by
        simp only [b2', c2', List.length_take, List.getElem_take, List.getElem_cons_zero, bj]
        congr 1; omega
      hca_end := by simp [a2', c2', a1]
      houter := hW1_outer'
      ha_chordless := fun i1 i2 hi2 hgap h => tb.ha_chordless i1 i2 hi2 hgap (hW1_le h)
      hb_chordless := fun i1 i2 hi2 hgap h => by
        simp only [b2', List.length_take, List.getElem_take] at hi2 h
        exact tb.hb_chordless i1 i2 (by omega) hgap (hW1_le h)
      hc_chordless := fun i1 i2 hi2 hgap => by simp [c2'] at hi2; omega }
  -- `T1` opaque mirror + rotate of `W2` by `W2.outerCycle.length - 1`:
  -- `a1' = [bj, a1]`, `b1' = c_path.reverse`, `c1' = (b_path.drop j).reverse`
  obtain ⟨T1, hT1_V, hT1_G, hT1_F, hT1_num, hT1_len, hT1_get⟩ :=
    exists_mirror_rotateOuter W2 (W2.outerCycle.length - 1)
  let a1' := [bj, a1]
  let b1' := c_path.reverse
  let c1' := (b_path.drop j).reverse
  have hd_vu : outerDist iv iu = (q - 1 - j) + (r - 1) := by
    have := outerDist_add_symm hne; omega
  have hW2_len : W2.outerCycle.length = (q - 1 - j) + (r - 1) + 1 := by
    rw [hW2_outer, W.outerArc_length, hd_vu]
  have hT1_outer : T1.outerCycle = a1'.dropLast ++ b1'.dropLast ++ c1'.dropLast := by
    apply List.ext_getElem
    · simp only [hT1_len, hW2_len, List.length_append, List.length_dropLast, List.length_reverse,
        List.length_drop, a1', b1', c1', List.length_cons, List.length_nil]; omega
    · intro m hm1 hm2
      rw [hT1_get m hm1]
      have hm_lt : m < (q - 1 - j) + (r - 1) + 1 := by omega
      have hidx_w2 : ∀ k (hk : k < W2.outerCycle.length),
          W2.outerCycle[k]'hk =
          W.outerCycle.get ⟨(iv.val + k) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := by
        intro k hk
        simp_rw [hW2_outer]; exact W.outerArc_getElem iv iu k (by rwa [← hW2_outer])
      rw [hidx_w2]
      by_cases hm0 : m = 0
      · subst hm0
        have hpos0 : (W2.outerCycle.length - 1 + 0) % W2.outerCycle.length =
            W2.outerCycle.length - 1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos0, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt iv.isLt]
        rw [hiv_get]; simp [a1']
      · have hpos : (W2.outerCycle.length - 1 + m) % W2.outerCycle.length = m - 1 := by
          have : W2.outerCycle.length - 1 + m = (m - 1) + W2.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos]
        by_cases h1 : m < 1 + (r - 1)
        · rw [List.getElem_append_left (by simp [a1', b1']; omega),
              List.getElem_append_right (by simp [a1']; omega),
              List.getElem_dropLast, List.getElem_reverse]
          have hc_get := tb.get_idxC (r - m) (by omega)
          simp only [IsThreeBoundary.idxC] at hc_get
          have hmod_eq : (iv.val + (W2.outerCycle.length - 1 - (m - 1))) % W.outerCycle.length =
              (p - 1 + (q - 1) + (r - m)) % W.outerCycle.length := by
            congr 1; simp only [iv, IsThreeBoundary.idxB]; omega
          simp_rw [hmod_eq]
          rw [hc_get]
          simp only [a1', List.length_dropLast, List.length_cons, List.length_nil]
          congr 1; omega
        · rw [List.getElem_append_right (by simp [a1', b1']; omega),
              List.getElem_dropLast, List.getElem_reverse, List.getElem_drop]
          have hb_get := tb.get_idxB (q - 1 - (m - r)) (by omega)
          simp only [IsThreeBoundary.idxB] at hb_get
          have hmod_eq : (iv.val + (W2.outerCycle.length - 1 - (m - 1))) % W.outerCycle.length =
              p - 1 + (q - 1 - (m - r)) := by
            rw [Nat.mod_eq_of_lt (by simp only [iv, IsThreeBoundary.idxB]; omega)]
            simp only [iv, IsThreeBoundary.idxB]; omega
          simp_rw [hmod_eq]
          rw [hb_get]
          simp only [a1', b1', List.length_append, List.length_dropLast, List.length_cons,
            List.length_nil, List.length_reverse, List.length_drop]
          congr 1; omega
  have tb1 : IsThreeBoundary T1 a1' b1' c1' :=
    { ha_len := by simp [a1']
      hb_len := by simp [b1']; omega
      hc_len := by simp [c1']; omega
      hab_end := by simp [a1', b1', tb.hca_end, a1]
      hbc_end := by
        simp only [b1', c1', List.getElem_reverse, List.length_reverse, List.length_drop,
          List.getElem_drop]
        simp_rw [show c_path.length - 1 - (c_path.length - 1) = 0 by omega,
          show j + (b_path.length - j - 1 - 0) = b_path.length - 1 by omega]
        exact tb.hbc_end.symm
      hca_end := by
        simp only [c1', a1', List.getElem_reverse, List.length_reverse, List.length_drop,
          List.getElem_drop, List.getElem_cons_zero, bj]
        congr 1; omega
      houter := hT1_outer
      ha_chordless := fun i1 i2 hi2 hgap => by simp [a1'] at hi2; omega
      hb_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT1_G] at h
        simp only [b1', List.length_reverse, List.getElem_reverse] at hi2 h
        exact tb.hc_chordless (r - 1 - i2) (r - 1 - i1) (by omega) (by omega)
          ((W.G.adj_comm _ _).mp (hW2_le h))
      hc_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT1_G] at h
        simp only [c1', List.length_reverse, List.length_drop, List.getElem_reverse, List.getElem_drop] at hi2 h
        exact tb.hb_chordless (j + (q - j - 1 - i2)) (j + (q - j - 1 - i1)) (by omega) (by omega)
          ((W.G.adj_comm _ _).mp (hW2_le h)) }
  obtain ⟨A1, B1, h1⟩ := ih13 T1 a1' b1' c1' tb1 (hT1_num.symm ▸ hW2_lt)
  obtain ⟨A2, B2, h2⟩ := ih13 W1 a2' b2' c2' tb2 hW1_lt
  have hext1 : ExtendableStellation W2.G W2.verts W2.innerFaces A1 B1 := by
    rw [← hT1_G, ← hT1_V, ← hT1_F]; exact h1.hext
  let S1 : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  let S2 : Set (StellVert V) := (stellVerts W1.verts W1.innerFaces : Set (StellVert V))
  have hS_union : S1 ∪ S2 = (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [← Finset.coe_union, stellVerts_union, Finset.union_comm W2.verts, hverts_union,
        Finset.union_comm W2.innerFaces, hfaces_union]
  have hS_inter : S1 ∩ S2 = {origVert a1, origVert bj} := by
    rw [← Finset.coe_inter, stellVerts_inter_of_disj_faces hfaces_disj.symm,
        Finset.inter_comm W2.verts, hverts_inter, hiu_get, hiv_get]
    ext x; cases x <;> simp
  have hA1_side_bja1 : IsSide A1 (origVert bj) (origVert a1) := by simpa [a1'] using h1.ha12_side
  have hB2_br_bja1 : IsCOGBridge B2 (origVert bj) (origVert a1) := by
    simpa [c2'] using h2.hc_bridges 0 (by simp [c2'])
  have hext : ExtendableStellation W.G W.verts W.innerFaces (B1 ⊔ A2) (A1 ⊔ B2) := by
    apply hext1.symm.of_union h2.hext
      (by rw [sup_comm, hsup]) (by rw [Finset.union_comm, hverts_union])
      hfaces_disj.symm (by rw [Finset.union_comm, hfaces_union])
    intro u v h2uv h1uv
    have hinf' : (W1.G ⊓ W2.G).Adj u v := ⟨h1uv, h2uv⟩
    rw [hinf, hiu_get, hiv_get] at hinf'
    have hnodup2 : ([a1, bj] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
      exact ⟨W.G.ne_of_adj hadj, by simp⟩
    rw [pathGraph_adj_iff hnodup2] at hinf'
    rcases hinf' with ⟨k, hk, heq⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have hB1_no : ¬ B1.Adj (origVert a1) (origVert bj) :=
      hext1.not_adj_right_of_left hA1_side_bja1.1.symm
    have hA2_no : ¬ A2.Adj (origVert a1) (origVert bj) :=
      h2.hext.not_adj_left_of_right hB2_br_bja1.1.symm
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => (hB1_no h).elim, fun h => (hA2_no h).elim⟩
    · exact ⟨fun h => (hB1_no h.symm).elim, fun h => (hA2_no h.symm).elim⟩
  have hB1_reach_c0_bj : B1.Reachable (origVert (b_path[q - 1]'(by omega))) (origVert bj) := by
    have hP := path_reachable (G := B1) (P := c1'.map origVert) (fun k hk => by
      simp only [List.length_map] at hk; simp only [List.getElem_map]
      exact (h1.hc_bridges k hk).1) (i := 0) (j := c1'.length - 1)
      (by simp [c1']; omega) (by simp [c1']; omega)
    simp only [List.getElem_map, c1', List.length_reverse, List.length_drop, List.getElem_reverse,
      List.getElem_drop] at hP
    simp_rw [show j + (b_path.length - j - 1 - 0) = b_path.length - 1 by omega,
      show j + (b_path.length - j - 1 - (b_path.length - j - 1)) = j by omega] at hP
    exact hP
  have hbj_S1 : origVert bj ∈ S1 := (hS_inter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)).1
  have hB1_2c_a1_bj : HasTwoCompsSep B1 S1 (origVert a1) (origVert bj) := by
    have h0 := h1.hB_2comp
    rw [hT1_V, hT1_F] at h0
    have hb1_0 : b1'[0]'(by simp [b1']; omega) = a1 := by simp [b1', tb.hca_end, a1]
    have hb1_last : b1'[b1'.length - 1]'(by simp [b1']; omega) = b_path[q - 1]'(by omega) := by
      simp only [b1', List.length_reverse, List.getElem_reverse]
      simp_rw [show c_path.length - 1 - (c_path.length - 1) = 0 by omega]
      exact tb.hbc_end.symm
    rw [hb1_0, hb1_last] at h0
    exact h0.replace_right hbj_S1 hB1_reach_c0_bj
  have hA_glue := h1.hB_cog.glue_twoComp_to_conn h2.hA_cog hext1.hsuppB h2.hext.hsuppA
    hS_inter hB1_2c_a1_bj h2.hA_conn
  have hS_inter_sw : S1 ∩ S2 = {origVert bj, origVert a1} := by rw [hS_inter, Set.pair_comm]
  have hB_cog : IsCOG (A1 ⊔ B2) :=
    h1.hA_cog.twoSum_side h2.hB_cog hext1.hsuppA h2.hext.hsuppB hS_inter_sw.subset
      hA1_side_bja1 hB2_br_bja1.isSide
  have hA1_conn : ConnectedOn A1 S1 := by
    have h0 := h1.hA_conn; rw [hT1_V, hT1_F] at h0; exact h0
  have hB_2comp : HasTwoCompsSep (A1 ⊔ B2) (stellVerts W.verts W.innerFaces : Set (StellVert V))
      (origVert (b_path[0]'(by omega))) (origVert (b_path[q - 1]'(by omega))) := by
    rw [← hS_union]
    have hB2_2c : HasTwoCompsSep B2 S2 (origVert (b_path[0]'(by omega))) (origVert bj) := by
      have h0 := h2.hB_2comp
      have h00 : b2'[0]'(by simp [b2']; omega) = b_path[0]'(by omega) := by simp [b2']
      have h0l : b2'[b2'.length - 1]'(by simp [b2']; omega) = bj := by
        simp only [b2', List.length_take, List.getElem_take, bj]; congr 1; omega
      rwa [h00, h0l] at h0
    have h2c_bj := hB2_2c.twoSum_right hext1.hsuppA h2.hext.hsuppB hS_inter_sw hB2_br_bja1.1 hA1_conn
    have hbq_S1 : origVert (b_path[q - 1]'(by omega)) ∈ S1 := by
      have h0 := h1.hB_2comp.2.1; rw [hT1_V, hT1_F] at h0
      have hb1_last : b1'[b1'.length - 1]'(by simp [b1']; omega) = b_path[q - 1]'(by omega) := by
        simp only [b1', List.length_reverse, List.getElem_reverse]
        simp_rw [show c_path.length - 1 - (c_path.length - 1) = 0 by omega]
        exact tb.hbc_end.symm
      rwa [hb1_last] at h0
    exact h2c_bj.replace_right (Or.inl hbq_S1)
      (reachable_mono le_sup_left (hA1_conn.2 _ hbj_S1 _ hbq_S1))
  refine ⟨B1 ⊔ A2, A1 ⊔ B2,
    ⟨hext, hA_glue.1, hB_cog, hS_union ▸ hA_glue.2.1, hB_2comp, ?_, ?_, ?_, ?_⟩⟩
  · exact hA_glue.2.2.2.2.1 _ _ h2.ha12_side
  · intro i hi hi1
    have hbr := h2.ha_bridges i hi hi1
    refine IsCOGBridge.twoSum_right_of_ne hext1.hsuppA h2.hext.hsuppB hS_inter_sw hB2_br_bja1 hbr ?_
    rintro (⟨_, h2'⟩ | ⟨h1', _⟩)
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxA (i + 1) hi).trans ((Sum.inl.inj h2').trans (tb.get_idxA 0 (by omega)).symm))
      have hval := congrArg Fin.val this; simp [IsThreeBoundary.idxA] at hval
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxA i (by omega)).trans ((Sum.inl.inj h1').trans (tb.get_idxA 0 (by omega)).symm))
      have hval := congrArg Fin.val this; simp [IsThreeBoundary.idxA] at hval; omega
  · intro k hk
    by_cases hkj : k < j
    · have hbr := h2.hb_bridges k (by simp [b2']; omega)
      simp only [b2', List.getElem_take] at hbr
      exact hA_glue.2.2.2.2.2 _ _ hbr
    · have hbr := h1.hc_bridges (q - 1 - (k + 1)) (by simp [c1']; omega)
      simp only [c1', List.length_drop, List.getElem_reverse, List.getElem_drop] at hbr
      simp_rw [show j + (b_path.length - j - 1 - (q - 1 - (k + 1))) = k + 1 by omega,
        show j + (b_path.length - j - 1 - (q - 1 - (k + 1) + 1)) = k by omega] at hbr
      exact hA_glue.2.2.2.1 _ _ hbr.symm
  · intro k hk
    have hbr := h1.hb_bridges (r - 1 - (k + 1)) (by simp [b1']; omega)
    simp only [b1', List.getElem_reverse] at hbr
    simp_rw [show c_path.length - 1 - (r - 1 - (k + 1)) = k + 1 by omega,
      show c_path.length - 1 - (r - 1 - (k + 1) + 1) = k by omega] at hbr
    exact IsCOGBridge.twoSum_left hext1.hsuppA h2.hext.hsuppB hS_inter_sw hA1_side_bja1.1 hB2_br_bja1 hbr.symm

/-! ### Case 1.2: Chord `a_i b_j` (`1 ≤ i < p - 1`, `1 ≤ j < q`, maximizing `j`) -/

private lemma case12_tb1 (W W2 T1 : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi : i + 1 < a_path.length)
    (hj1 : 1 ≤ j) (hj : j < b_path.length)
    (hmax : ∀ (i' j' : ℕ) (_hi1' : 1 ≤ i') (_hi' : i' + 1 < a_path.length)
      (_hj_gt : j < j') (hj' : j' < b_path.length),
      ¬ W.G.Adj (a_path[i']'(by omega)) (b_path[j']'hj'))
    (hW2_outer : W2.outerCycle = W.outerArc (tb.idxB j hj) (tb.idxA i (by omega)))
    (hW2_le : W2.G ≤ W.G)
    (hT1_G : T1.G = W2.G)
    (hT1_len : T1.outerCycle.length = W2.outerCycle.length)
    (hT1_get : ∀ (m : ℕ) (hm : m < T1.outerCycle.length),
      T1.outerCycle[m]'hm =
      W2.outerCycle[((b_path.length - 1 - j) + (c_path.length - 1) + m) % W2.outerCycle.length]'(
        Nat.mod_lt _ (by have := W2.houter_len; omega))) :
    IsThreeBoundary T1 (a_path.take (i + 1)) (a_path[i]'(by omega) :: b_path.drop j) c_path := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  let p := a_path.length; let q := b_path.length; let r := c_path.length
  let ai := a_path[i]'(by omega)
  let iu := tb.idxA i (by omega); let iv := tb.idxB j hj
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp [iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB] at this; omega
  have hd_uv : outerDist iu iv = (p - 1 - i) + j := by
    unfold outerDist; simp only [iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB]
    have : p - 1 + j + W.outerCycle.length - i = ((p - 1 - i) + j) + W.outerCycle.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_vu : outerDist iv iu = (q - 1 - j) + (r - 1) + i := by
    have := outerDist_add_symm hne; omega
  let rot1 := (b_path.length - 1 - j) + (c_path.length - 1)
  let a1' := a_path.take (i + 1); let b1' := ai :: b_path.drop j; let c1' := c_path
  have hW2_len : W2.outerCycle.length = (q - 1 - j) + (r - 1) + i + 1 := by
    rw [hW2_outer, W.outerArc_length, hd_vu]
  have hT1_outer : T1.outerCycle = a1'.dropLast ++ b1'.dropLast ++ c1'.dropLast := by
    apply List.ext_getElem
    · simp only [hT1_len, hW2_len, List.length_append, List.length_dropLast, List.length_take,
        List.length_cons, List.length_drop, a1', b1', c1']; omega
    · intro m hm1 hm2
      rw [hT1_get m hm1]
      have hm_lt : m < (q - 1 - j) + (r - 1) + i + 1 := by omega
      have hget2 : ∀ k (hk : k < W2.outerCycle.length),
          W2.outerCycle[k]'hk =
          W.outerCycle.get ⟨(iv.val + k) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := by
        intro k hk; simp_rw [hW2_outer]; exact W.outerArc_getElem iv iu k (by rwa [← hW2_outer])
      rw [hget2]
      by_cases h1 : m < i
      · have hpos : (rot1 + m) % W2.outerCycle.length = rot1 + m := Nat.mod_eq_of_lt (by dsimp [rot1]; omega)
        change W.outerCycle.get ⟨(iv.val + (rot1 + m) % W2.outerCycle.length) % W.outerCycle.length, _⟩ = _
        simp_rw [hpos]
        have hmod : (iv.val + (rot1 + m)) % W.outerCycle.length = m := by
          have : iv.val + (rot1 + m) = m + W.outerCycle.length := by
            simp only [iv, IsThreeBoundary.idxB, rot1]; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hmod]
        rw [List.getElem_append_left (by simp [a1', b1']; omega),
            List.getElem_append_left (by simp [a1']; omega), List.getElem_dropLast, List.getElem_take]
        have := tb.get_idxA m (by omega); simpa [IsThreeBoundary.idxA] using this
      · by_cases h2 : m = i
        · subst h2
          have hpos : (rot1 + m) % W2.outerCycle.length = rot1 + m := Nat.mod_eq_of_lt (by dsimp [rot1]; omega)
          change W.outerCycle.get ⟨(iv.val + (rot1 + m) % W2.outerCycle.length) % W.outerCycle.length, _⟩ = _
          simp_rw [hpos]
          have hmod : (iv.val + (rot1 + m)) % W.outerCycle.length = m := by
            have : iv.val + (rot1 + m) = m + W.outerCycle.length := by
              simp only [iv, IsThreeBoundary.idxB, rot1]; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp_rw [hmod]
          rw [List.getElem_append_left (by simp [a1', b1']; omega),
              List.getElem_append_right (by simp [a1']), List.getElem_dropLast]
          simp_rw [show m - a1'.dropLast.length = 0 by simp [a1']; omega]
          have := tb.get_idxA m (by omega); simpa [IsThreeBoundary.idxA, b1', ai] using this
        · have hpos : (rot1 + m) % W2.outerCycle.length = m - i - 1 := by
            have : rot1 + m = (m - i - 1) + W2.outerCycle.length := by dsimp [rot1]; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          change W.outerCycle.get ⟨(iv.val + (rot1 + m) % W2.outerCycle.length) % W.outerCycle.length, _⟩ = _
          simp_rw [hpos]
          by_cases h3 : m < i + 1 + (q - 1 - j)
          · have hmod : (iv.val + (m - i - 1)) % W.outerCycle.length = p - 1 + (j + (m - i - 1)) := by
              rw [Nat.mod_eq_of_lt (by simp only [iv, IsThreeBoundary.idxB]; omega)]
              simp only [iv, IsThreeBoundary.idxB]; omega
            simp_rw [hmod]
            rw [List.getElem_append_left (by simp [a1', b1']; omega),
                List.getElem_append_right (by simp [a1']; omega), List.getElem_dropLast]
            have hidx_pos : m - a1'.dropLast.length = (m - i - 1) + 1 := by simp [a1']; omega
            simp_rw [hidx_pos, b1', List.getElem_cons_succ, List.getElem_drop]
            have := tb.get_idxB (j + (m - i - 1)) (by omega); simpa [IsThreeBoundary.idxB] using this
          · have hmod : (iv.val + (m - i - 1)) % W.outerCycle.length =
                (p - 1 + (q - 1) + (m - (i + 1 + (q - 1 - j)))) % W.outerCycle.length := by
              congr 1; simp only [iv, IsThreeBoundary.idxB]; omega
            simp_rw [hmod]
            rw [List.getElem_append_right (by simp [a1', b1']; omega), List.getElem_dropLast]
            have := tb.get_idxC (m - (i + 1 + (q - 1 - j))) (by omega)
            simp only [IsThreeBoundary.idxC] at this; rw [this]
            simp only [a1', b1', List.length_append, List.length_dropLast, List.length_take,
              List.length_cons, List.length_drop]
            congr 1; omega
  exact
    { ha_len := by simp; omega
      hb_len := by simp; omega
      hc_len := hc
      hab_end := by
        simp only [List.length_take, List.getElem_take, List.getElem_cons_zero]
        congr 1; omega
      hbc_end := by
        simp only [List.length_cons, List.length_drop]
        simp_rw [show b_path.length - j + 1 - 1 = (b_path.length - j - 1) + 1 by omega]
        rw [List.getElem_cons_succ, List.getElem_drop]
        simp_rw [show j + (b_path.length - j - 1) = b_path.length - 1 by omega]
        exact tb.hbc_end
      hca_end := by simp [tb.hca_end]
      houter := hT1_outer
      ha_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT1_G] at h; simp only [List.length_take, List.getElem_take] at hi2 h
        exact tb.ha_chordless i1 i2 (by omega) hgap (hW2_le h)
      hb_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT1_G] at h; have hW := hW2_le h
        cases i1 with
        | zero =>
          cases i2 with
          | zero => omega
          | succ k =>
            simp only [List.length_cons, List.length_drop, List.getElem_cons_zero,
              List.getElem_cons_succ, List.getElem_drop] at hi2 hW
            exact hmax i (j + k) hi1 hi (by omega) (by omega) hW
        | succ k1 =>
          cases i2 with
          | zero => omega
          | succ k2 =>
            simp only [List.length_cons, List.length_drop, List.getElem_cons_succ,
              List.getElem_drop] at hi2 hW
            exact tb.hb_chordless (j + k1) (j + k2) (by omega) (by omega) hW
      hc_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT1_G] at h; exact tb.hc_chordless i1 i2 hi2 hgap (hW2_le h) }

private lemma case12_tb2 (W W1 T2 : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi : i + 1 < a_path.length)
    (hj1 : 1 ≤ j) (hj : j < b_path.length)
    (hW1_outer : W1.outerCycle = W.outerArc (tb.idxA i (by omega)) (tb.idxB j hj))
    (hW1_le : W1.G ≤ W.G)
    (hT2_G : T2.G = W1.G)
    (hT2_len : T2.outerCycle.length = W1.outerCycle.length)
    (hT2_get : ∀ (m : ℕ) (hm : m < T2.outerCycle.length),
      T2.outerCycle[m]'hm =
      W1.outerCycle[W1.outerCycle.length - 1 - ((W1.outerCycle.length - 1 + m) % W1.outerCycle.length)]'(by
        have hlt := Nat.mod_lt (W1.outerCycle.length - 1 + m) (by have := W1.houter_len; omega : 0 < W1.outerCycle.length)
        omega)) :
    IsThreeBoundary T2 [a_path[i]'(by omega), b_path[j]'hj]
      (b_path.take (j + 1)).reverse (a_path.drop i).reverse := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  let p := a_path.length; let q := b_path.length
  let ai := a_path[i]'(by omega); let bj := b_path[j]'hj
  let iu := tb.idxA i (by omega); let iv := tb.idxB j hj
  have hiu_get : W.outerCycle.get iu = ai := tb.get_idxA i (by omega)
  have hd_uv : outerDist iu iv = (p - 1 - i) + j := by
    unfold outerDist; simp only [iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB]
    have : p - 1 + j + W.outerCycle.length - i = ((p - 1 - i) + j) + W.outerCycle.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let a2' := [ai, bj]; let b2' := (b_path.take (j + 1)).reverse; let c2' := (a_path.drop i).reverse
  have hW1_len : W1.outerCycle.length = (p - 1 - i) + j + 1 := by
    rw [hW1_outer, W.outerArc_length, hd_uv]
  have hT2_outer : T2.outerCycle = a2'.dropLast ++ b2'.dropLast ++ c2'.dropLast := by
    apply List.ext_getElem
    · simp only [hT2_len, hW1_len, List.length_append, List.length_dropLast, List.length_reverse,
        List.length_take, List.length_drop, a2', b2', c2', List.length_cons, List.length_nil]; omega
    · intro m hm1 hm2
      rw [hT2_get m hm1]
      have hm_lt : m < (p - 1 - i) + j + 1 := by omega
      have hget1 : ∀ k (hk : k < W1.outerCycle.length),
          W1.outerCycle[k]'hk =
          W.outerCycle.get ⟨(iu.val + k) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := by
        intro k hk; simp_rw [hW1_outer]; exact W.outerArc_getElem iu iv k (by rwa [← hW1_outer])
      rw [hget1]
      by_cases hm0 : m = 0
      · subst hm0
        have hpos0 : (W1.outerCycle.length - 1 + 0) % W1.outerCycle.length =
            W1.outerCycle.length - 1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos0, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt iu.isLt]
        rw [hiu_get]; simp [a2']
      · have hpos : (W1.outerCycle.length - 1 + m) % W1.outerCycle.length = m - 1 := by
          have : W1.outerCycle.length - 1 + m = (m - 1) + W1.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos]
        by_cases h1 : m < 1 + j
        · rw [List.getElem_append_left (by simp [a2', b2']; omega),
              List.getElem_append_right (by simp [a2']; omega),
              List.getElem_dropLast, List.getElem_reverse, List.getElem_take]
          have hmod : (iu.val + (W1.outerCycle.length - 1 - (m - 1))) % W.outerCycle.length =
              p - 1 + (j + 1 - m) := by
            rw [Nat.mod_eq_of_lt (by simp only [iu, IsThreeBoundary.idxA]; omega)]
            simp only [iu, IsThreeBoundary.idxA]; omega
          simp_rw [hmod]
          have := tb.get_idxB (j + 1 - m) (by omega)
          simp only [IsThreeBoundary.idxB] at this; rw [this]
          simp only [a2', List.length_dropLast, List.length_cons, List.length_nil, List.length_take]
          congr 1; omega
        · rw [List.getElem_append_right (by simp [a2', b2']; omega),
              List.getElem_dropLast, List.getElem_reverse, List.getElem_drop]
          have hmod : (iu.val + (W1.outerCycle.length - 1 - (m - 1))) % W.outerCycle.length =
              p - 1 - (m - (1 + j)) := by
            rw [Nat.mod_eq_of_lt (by simp only [iu, IsThreeBoundary.idxA]; omega)]
            simp only [iu, IsThreeBoundary.idxA]; omega
          simp_rw [hmod]
          have := tb.get_idxA (p - 1 - (m - (1 + j))) (by omega)
          simp only [IsThreeBoundary.idxA] at this; rw [this]
          simp only [a2', b2', List.length_append, List.length_dropLast, List.length_cons,
            List.length_nil, List.length_reverse, List.length_take, List.length_drop]
          congr 1; omega
  exact
    { ha_len := by simp
      hb_len := by simp; omega
      hc_len := by simp; omega
      hab_end := by
        simp only [List.length_cons, List.length_nil, List.getElem_reverse,
          List.getElem_take, List.length_take, Nat.reduceAdd, Nat.add_one_sub_one,
          List.getElem_cons_succ, List.getElem_cons_zero]
        congr 1; omega
      hbc_end := by
        simp only [List.length_reverse, List.length_take, List.length_drop,
          List.getElem_reverse, List.getElem_take, List.getElem_drop]
        simp_rw [show min (j + 1) b_path.length - 1 - (min (j + 1) b_path.length - 1) = 0 by omega,
          show i + (a_path.length - i - 1 - 0) = a_path.length - 1 by omega]
        exact tb.hab_end.symm
      hca_end := by
        simp only [List.length_reverse, List.length_drop, List.getElem_reverse,
          List.getElem_drop, List.getElem_cons_zero]
        congr 1; omega
      houter := hT2_outer
      ha_chordless := fun i1 i2 hi2 hgap => by simp at hi2; omega
      hb_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT2_G] at h
        simp only [List.length_reverse, List.length_take, List.getElem_reverse, List.getElem_take] at hi2 h
        exact tb.hb_chordless (min (j + 1) q - 1 - i2) (min (j + 1) q - 1 - i1) (by omega) (by omega)
          ((W.G.adj_comm _ _).mp (hW1_le h))
      hc_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT2_G] at h
        simp only [List.length_reverse, List.length_drop, List.getElem_reverse, List.getElem_drop] at hi2 h
        exact tb.ha_chordless (i + (p - i - 1 - i2)) (i + (p - i - 1 - i1)) (by omega) (by omega)
          ((W.G.adj_comm _ _).mp (hW1_le h)) }

theorem prop13_case_12 (W : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi : i + 1 < a_path.length)
    (hj1 : 1 ≤ j) (hj : j < b_path.length)
    (hadj : W.G.Adj (a_path[i]'(by omega)) (b_path[j]'hj))
    (hmax : ∀ (i' j' : ℕ) (_hi1' : 1 ≤ i') (_hi' : i' + 1 < a_path.length)
      (_hj_gt : j < j') (hj' : j' < b_path.length),
      ¬ W.G.Adj (a_path[i']'(by omega)) (b_path[j']'hj'))
    (ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
      (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < W.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B) :
    ∃ A B : SimpleGraph (StellVert V), Property13Inv W a_path b_path c_path tb A B := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  let p := a_path.length; let q := b_path.length; let r := c_path.length
  let ai := a_path[i]'(by omega); let bj := b_path[j]'hj
  let iu := tb.idxA i (by omega); let iv := tb.idxB j hj
  have hiu_get : W.outerCycle.get iu = ai := tb.get_idxA i (by omega)
  have hiv_get : W.outerCycle.get iv = bj := tb.get_idxB j hj
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp [iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB] at this; omega
  have hn1 : cycNext W.houter_len iu ≠ iv := fun h => by
    have := congrArg Fin.val h
    simp only [cycNext, iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hn2 : cycNext W.houter_len iv ≠ iu := fun h => by
    have hval := congrArg Fin.val h
    simp only [cycNext, iu, iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB] at hval
    by_cases hlt : p - 1 + j + 1 < W.outerCycle.length
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hwrap : p - 1 + j + 1 = W.outerCycle.length := by omega
      rw [hwrap, Nat.mod_self] at hval; omega
  obtain ⟨W1, W2, hW1_outer, hW2_outer, hW1_le, hW2_le, hsup, hinf, hverts_union, hverts_inter,
    hfaces_disj, hfaces_union, hW1_lt, hW2_lt⟩ :=
    W.splitAlongChord iu iv hne (by rw [hiu_get, hiv_get]; exact hadj) hn1 hn2
  obtain ⟨T1, hT1_V, hT1_G, hT1_F, hT1_num, hT1_len, hT1_get⟩ :=
    exists_rotateOuter W2 ((q - 1 - j) + (r - 1))
  obtain ⟨T2, hT2_V, hT2_G, hT2_F, hT2_num, hT2_len, hT2_get⟩ :=
    exists_mirror_rotateOuter W1 (W1.outerCycle.length - 1)
  let a1' := a_path.take (i + 1); let b1' := ai :: b_path.drop j; let c1' := c_path
  let a2' := [ai, bj]; let b2' := (b_path.take (j + 1)).reverse; let c2' := (a_path.drop i).reverse
  have tb1 : IsThreeBoundary T1 a1' b1' c1' :=
    case12_tb1 W W2 T1 tb i j hi1 hi hj1 hj hmax hW2_outer hW2_le hT1_G hT1_len hT1_get
  have tb2 : IsThreeBoundary T2 a2' b2' c2' :=
    case12_tb2 W W1 T2 tb i j hi1 hi hj1 hj hW1_outer hW1_le hT2_G hT2_len hT2_get
  obtain ⟨A1, B1, h1⟩ := ih13 T1 a1' b1' c1' tb1 (hT1_num.symm ▸ hW2_lt)
  obtain ⟨A2, B2, h2⟩ := ih13 T2 a2' b2' c2' tb2 (hT2_num.symm ▸ hW1_lt)
  have hext1 : ExtendableStellation W2.G W2.verts W2.innerFaces A1 B1 := by
    rw [← hT1_G, ← hT1_V, ← hT1_F]; exact h1.hext
  have hext2 : ExtendableStellation W1.G W1.verts W1.innerFaces A2 B2 := by
    rw [← hT2_G, ← hT2_V, ← hT2_F]; exact h2.hext
  let S1 : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  let S2 : Set (StellVert V) := (stellVerts W1.verts W1.innerFaces : Set (StellVert V))
  have hS_union : S1 ∪ S2 = (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [← Finset.coe_union, stellVerts_union, Finset.union_comm W2.verts, hverts_union,
        Finset.union_comm W2.innerFaces, hfaces_union]
  have hS_inter : S1 ∩ S2 = {origVert ai, origVert bj} := by
    rw [← Finset.coe_inter, stellVerts_inter_of_disj_faces hfaces_disj.symm,
        Finset.inter_comm W2.verts, hverts_inter, hiu_get, hiv_get]
    ext x; cases x <;> simp
  have hA1_br_aibj : IsCOGBridge A1 (origVert ai) (origVert bj) := by
    have h0 := h1.hb_bridges 0 (by simp [b1']; omega); simpa [b1', bj] using h0
  have hA2_side_aibj : IsSide A2 (origVert ai) (origVert bj) := by simpa [a2'] using h2.ha12_side
  have hext : ExtendableStellation W.G W.verts W.innerFaces (A1 ⊔ A2) (B1 ⊔ B2) := by
    apply hext1.of_union hext2
      (by rw [sup_comm, hsup]) (by rw [Finset.union_comm, hverts_union])
      hfaces_disj.symm (by rw [Finset.union_comm, hfaces_union])
    intro u v h2uv h1uv
    have hinf' : (W1.G ⊓ W2.G).Adj u v := ⟨h1uv, h2uv⟩
    rw [hinf, hiu_get, hiv_get] at hinf'
    have hnodup2 : ([ai, bj] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
      exact ⟨W.G.ne_of_adj hadj, by simp⟩
    rw [pathGraph_adj_iff hnodup2] at hinf'
    rcases hinf' with ⟨k, hk, heq⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => hA2_side_aibj.1, fun _ => hA1_br_aibj.1⟩
    · exact ⟨fun _ => hA2_side_aibj.1.symm, fun _ => hA1_br_aibj.1.symm⟩
  have hA_cog : IsCOG (A1 ⊔ A2) :=
    h1.hA_cog.twoSum_side h2.hA_cog hext1.hsuppA hext2.hsuppA hS_inter.subset
      hA1_br_aibj.isSide hA2_side_aibj
  have hA1_conn : ConnectedOn A1 S1 := by have h0 := h1.hA_conn; rw [hT1_V, hT1_F] at h0; exact h0
  have hA2_conn : ConnectedOn A2 S2 := by have h0 := h2.hA_conn; rw [hT2_V, hT2_F] at h0; exact h0
  have hA_conn : ConnectedOn (A1 ⊔ A2) (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [← hS_union]
    have hai_inter : origVert ai ∈ S1 ∩ S2 := hS_inter.symm ▸ Set.mem_insert _ _
    exact ConnectedOn.of_sup_overlap hA1_conn hA2_conn hai_inter.1 hai_inter.2
  have hB1_2c : HasTwoCompsSep B1 S1 (origVert ai) (origVert (b_path[q - 1]'(by omega))) := by
    have h0 := h1.hB_2comp; rw [hT1_V, hT1_F] at h0
    have h00 : b1'[0]'(by simp [b1']) = ai := rfl
    have h0l : b1'[b1'.length - 1]'(by simp [b1']) = b_path[q - 1]'(by omega) := by
      simp only [b1', List.length_cons, List.length_drop]
      simp_rw [show b_path.length - j + 1 - 1 = (b_path.length - j - 1) + 1 by omega]
      rw [List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
    rwa [h00, h0l] at h0
  have hB2_reach_b0_ai : B2.Reachable (origVert (b_path[0]'(by omega))) (origVert ai) := by
    have hP := path_reachable (G := B2) (P := c2'.map origVert) (fun k hk => by
      simp only [List.length_map] at hk; simp only [List.getElem_map]
      exact (h2.hc_bridges k hk).1) (i := 0) (j := c2'.length - 1)
      (by simp [c2']; omega) (by simp [c2']; omega)
    simp only [List.getElem_map, c2', List.length_reverse, List.length_drop, List.getElem_reverse,
      List.getElem_drop] at hP
    simp_rw [show i + (a_path.length - i - 1 - 0) = a_path.length - 1 by omega,
      show i + (a_path.length - i - 1 - (a_path.length - i - 1)) = i by omega, tb.hab_end] at hP
    exact hP
  have hB2_2c : HasTwoCompsSep B2 S2 (origVert bj) (origVert ai) := by
    have h0 := h2.hB_2comp; rw [hT2_V, hT2_F] at h0
    have h00 : b2'[0]'(by simp [b2']; omega) = bj := by
      simp only [b2', List.length_take, List.getElem_reverse, List.getElem_take, bj]; congr 1; omega
    have h0l : b2'[b2'.length - 1]'(by simp [b2']; omega) = b_path[0]'(by omega) := by
      simp only [b2', List.length_reverse, List.length_take, List.getElem_reverse, List.getElem_take]
      congr 1; omega
    rw [h00, h0l] at h0
    exact h0.replace_right (hS_inter.symm ▸ Set.mem_insert _ _).2 hB2_reach_b0_ai
  have hB_glue := h1.hB_cog.glue_twoComp_to_twoComp h2.hB_cog hext1.hsuppB hext2.hsuppB
    (by rw [hS_inter, Set.pair_comm]) hB1_2c hB2_2c
  have hB_2comp : HasTwoCompsSep (B1 ⊔ B2) (stellVerts W.verts W.innerFaces : Set (StellVert V))
      (origVert (b_path[0]'(by omega))) (origVert (b_path[q - 1]'(by omega))) := by
    rw [← hS_union]
    have hb0_S2 : origVert (b_path[0]'(by omega)) ∈ S2 := by
      have h0 := h2.hB_2comp.2.1; rw [hT2_V, hT2_F] at h0
      have h0l : b2'[b2'.length - 1]'(by simp [b2']; omega) = b_path[0]'(by omega) := by
        simp only [b2', List.length_reverse, List.length_take, List.getElem_reverse, List.getElem_take]
        congr 1; omega
      rwa [h0l] at h0
    exact hB_glue.2.1.replace_left (Or.inr hb0_S2) (reachable_mono le_sup_right hB2_reach_b0_ai.symm)
  have hS_inter_rev : S2 ∩ S1 = {origVert ai, origVert bj} := by rw [Set.inter_comm, hS_inter]
  refine ⟨A1 ⊔ A2, B1 ⊔ B2, ⟨hext, hA_cog, hB_glue.1, hA_conn, hB_2comp, ?_, ?_, ?_, ?_⟩⟩
  · rw [sup_comm]
    have hs1 : IsSide A1 (origVert (a_path[0]'(by omega))) (origVert (a_path[1]'(by omega))) := by
      have := h1.ha12_side; simpa [a1'] using this
    refine IsSide.twoSum_right_of_ne hext2.hsuppA hext1.hsuppA hS_inter_rev hA1_br_aibj hs1 ?_
    rintro (⟨_, h2'⟩ | ⟨h1', _⟩)
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxA 1 (by omega)).trans ((Sum.inl.inj h2').trans (tb.get_idxB j hj).symm))
      have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA, IsThreeBoundary.idxB] at hval; omega
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxA 0 (by omega)).trans ((Sum.inl.inj h1').trans (tb.get_idxB j hj).symm))
      have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA, IsThreeBoundary.idxB] at hval; omega
  · intro k hk hk1
    by_cases hki : k < i
    · have hbr := h1.ha_bridges k (by simp [a1']; omega) hk1
      simp only [a1', List.getElem_take] at hbr
      exact hB_glue.2.2.2.1 _ _ hbr
    · have hbr := h2.hc_bridges (p - 1 - (k + 1)) (by simp [c2']; omega)
      simp only [c2', List.length_drop, List.getElem_reverse, List.getElem_drop] at hbr
      simp_rw [show i + (a_path.length - i - 1 - (p - 1 - (k + 1))) = k + 1 by omega,
        show i + (a_path.length - i - 1 - (p - 1 - (k + 1) + 1)) = k by omega] at hbr
      exact hB_glue.2.2.2.2.2 _ _ hbr.symm
  · intro k hk
    rw [sup_comm]
    by_cases hkj : k < j
    · have hbr := h2.hb_bridges (j - 1 - k) (by simp [b2']; omega)
      simp only [b2', List.length_take, List.getElem_reverse, List.getElem_take] at hbr
      simp_rw [show min (j + 1) b_path.length - 1 - (j - 1 - k) = k + 1 by omega,
        show min (j + 1) b_path.length - 1 - (j - 1 - k + 1) = k by omega] at hbr
      exact IsCOGBridge.twoSum_left hext2.hsuppA hext1.hsuppA hS_inter_rev hA2_side_aibj.1 hA1_br_aibj hbr.symm
    · have hbr := h1.hb_bridges (k - j + 1) (by simp [b1']; omega)
      simp only [b1', List.getElem_cons_succ, List.getElem_drop] at hbr
      simp_rw [show j + (k - j) = k by omega, show j + (k - j + 1) = k + 1 by omega] at hbr
      refine IsCOGBridge.twoSum_right_of_ne hext2.hsuppA hext1.hsuppA hS_inter_rev hA1_br_aibj hbr ?_
      rintro (⟨h1', _⟩ | ⟨_, h2'⟩)
      · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
          ((tb.get_idxB k (by omega)).trans ((Sum.inl.inj h1').trans (tb.get_idxA i (by omega)).symm))
        have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA, IsThreeBoundary.idxB] at hval; omega
      · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
          ((tb.get_idxB (k + 1) hk).trans ((Sum.inl.inj h2').trans (tb.get_idxA i (by omega)).symm))
        have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA, IsThreeBoundary.idxB] at hval; omega
  · intro k hk; exact hB_glue.2.2.2.1 _ _ (h1.hc_bridges k hk)

/-! ### Case 1.3: Chord `a_i c_j` (`1 ≤ i < p`, `1 ≤ j < r - 1`, maximizing `i`) -/

private lemma case13_tb1 (W W2 T1 : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi : i < a_path.length)
    (hj1 : 1 ≤ j) (hj : j + 1 < c_path.length)
    (hW2_outer : W2.outerCycle = W.outerArc (tb.idxC j (by omega)) (tb.idxA i hi))
    (hW2_le : W2.G ≤ W.G)
    (hT1_G : T1.G = W2.G)
    (hT1_len : T1.outerCycle.length = W2.outerCycle.length)
    (hT1_get : ∀ (m : ℕ) (hm : m < T1.outerCycle.length),
      T1.outerCycle[m]'hm =
      W2.outerCycle[(c_path.length - 1 - j + m) % W2.outerCycle.length]'(
        Nat.mod_lt _ (by have := W2.houter_len; omega))) :
    IsThreeBoundary T1 (a_path.take (i + 1)) [a_path[i]'hi, c_path[j]'(by omega)] (c_path.drop j) := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  let p := a_path.length; let q := b_path.length; let r := c_path.length
  let ai := a_path[i]'hi; let cj := c_path[j]'(by omega)
  let iu := tb.idxA i hi; let iv := tb.idxC j (by omega)
  have hiv_val : iv.val = (p - 1) + (q - 1) + j := by
    simp only [iv, IsThreeBoundary.idxC]; exact Nat.mod_eq_of_lt (by omega)
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; rw [hiv_val] at this; simp [iu, IsThreeBoundary.idxA] at this; omega
  have hd_uv : outerDist iu iv = (p - 1 - i) + (q - 1) + j := by
    unfold outerDist; rw [hiv_val]; simp only [iu, IsThreeBoundary.idxA]
    have : p - 1 + (q - 1) + j + W.outerCycle.length - i =
        ((p - 1 - i) + (q - 1) + j) + W.outerCycle.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_vu : outerDist iv iu = (r - 1 - j) + i := by
    have := outerDist_add_symm hne; omega
  let a1' := a_path.take (i + 1); let b1' := [ai, cj]; let c1' := c_path.drop j
  have hW2_len : W2.outerCycle.length = (r - 1 - j) + i + 1 := by
    rw [hW2_outer, W.outerArc_length, hd_vu]
  have hT1_outer : T1.outerCycle = a1'.dropLast ++ b1'.dropLast ++ c1'.dropLast := by
    apply List.ext_getElem
    · simp only [hT1_len, hW2_len, List.length_append, List.length_dropLast, List.length_take,
        List.length_drop, a1', b1', c1', List.length_cons, List.length_nil]; omega
    · intro m hm1 hm2
      rw [hT1_get m hm1]
      have hm_lt : m < (r - 1 - j) + i + 1 := by omega
      have hget2 : ∀ k (hk : k < W2.outerCycle.length),
          W2.outerCycle[k]'hk =
          W.outerCycle.get ⟨(iv.val + k) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := by
        intro k hk; simp_rw [hW2_outer]; exact W.outerArc_getElem iv iu k (by rwa [← hW2_outer])
      rw [hget2]
      by_cases h1 : m < i
      · have hpos : (c_path.length - 1 - j + m) % W2.outerCycle.length = c_path.length - 1 - j + m :=
          Nat.mod_eq_of_lt (by omega)
        simp_rw [hpos]
        have hmod : (iv.val + (c_path.length - 1 - j + m)) % W.outerCycle.length = m := by
          have : iv.val + (c_path.length - 1 - j + m) = m + W.outerCycle.length := by rw [hiv_val]; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hmod]
        rw [List.getElem_append_left (by simp [a1', b1']; omega),
            List.getElem_append_left (by simp [a1']; omega), List.getElem_dropLast, List.getElem_take]
        have := tb.get_idxA m (by omega); simpa [IsThreeBoundary.idxA] using this
      · by_cases h2 : m = i
        · subst h2
          have hpos : (c_path.length - 1 - j + m) % W2.outerCycle.length = c_path.length - 1 - j + m :=
            Nat.mod_eq_of_lt (by omega)
          simp_rw [hpos]
          have hmod : (iv.val + (c_path.length - 1 - j + m)) % W.outerCycle.length = m := by
            have : iv.val + (c_path.length - 1 - j + m) = m + W.outerCycle.length := by rw [hiv_val]; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp_rw [hmod]
          rw [List.getElem_append_left (by simp [a1', b1']; omega),
              List.getElem_append_right (by simp [a1'])]
          simp_rw [show m - a1'.dropLast.length = 0 by simp [a1']; omega]
          have := tb.get_idxA m (by omega); simpa [IsThreeBoundary.idxA, b1', ai] using this
        · have hpos : (c_path.length - 1 - j + m) % W2.outerCycle.length = m - i - 1 := by
            have : c_path.length - 1 - j + m = (m - i - 1) + W2.outerCycle.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp_rw [hpos]
          have hmod : (iv.val + (m - i - 1)) % W.outerCycle.length =
              (p - 1 + (q - 1) + (j + (m - i - 1))) % W.outerCycle.length := by
            congr 1; rw [hiv_val]; omega
          simp_rw [hmod]
          rw [List.getElem_append_right (by simp [a1', b1']; omega), List.getElem_dropLast, List.getElem_drop]
          have := tb.get_idxC (j + (m - i - 1)) (by omega)
          simp only [IsThreeBoundary.idxC] at this; rw [this]
          simp only [a1', b1', List.length_append, List.length_dropLast, List.length_take,
            List.length_cons, List.length_nil]
          congr 1; omega
  exact
    { ha_len := by simp; omega
      hb_len := by simp
      hc_len := by simp; omega
      hab_end := by
        simp only [List.length_take, List.getElem_take, List.getElem_cons_zero]
        congr 1; omega
      hbc_end := by simp
      hca_end := by
        simp only [List.length_drop, List.getElem_drop, List.getElem_take]
        simp_rw [show j + (c_path.length - j - 1) = c_path.length - 1 by omega]
        exact tb.hca_end
      houter := hT1_outer
      ha_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT1_G] at h; simp only [List.length_take, List.getElem_take] at hi2 h
        exact tb.ha_chordless i1 i2 (by omega) hgap (hW2_le h)
      hb_chordless := fun i1 i2 hi2 hgap => by simp at hi2; omega
      hc_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT1_G] at h; simp only [List.length_drop, List.getElem_drop] at hi2 h
        exact tb.hc_chordless (j + i1) (j + i2) (by omega) (by omega) (hW2_le h) }

private lemma case13_tb2 (W W1 T2 : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi : i < a_path.length)
    (hj1 : 1 ≤ j) (hj : j + 1 < c_path.length)
    (hmax : ∀ (i' j' : ℕ) (_hi_gt : i < i') (hi' : i' < a_path.length)
      (_hj1' : 1 ≤ j') (_hj' : j' + 1 < c_path.length),
      ¬ W.G.Adj (a_path[i']'hi') (c_path[j']'(by omega)))
    (hW1_outer : W1.outerCycle = W.outerArc (tb.idxA i hi) (tb.idxC j (by omega)))
    (hW1_le : W1.G ≤ W.G)
    (hT2_G : T2.G = W1.G)
    (hT2_len : T2.outerCycle.length = W1.outerCycle.length)
    (hT2_get : ∀ (m : ℕ) (hm : m < T2.outerCycle.length),
      T2.outerCycle[m]'hm =
      W1.outerCycle[(W1.outerCycle.length - 1 + m) % W1.outerCycle.length]'(
        Nat.mod_lt _ (by have := W1.houter_len; omega))) :
    IsThreeBoundary T2 (c_path[j]'(by omega) :: a_path.drop i) b_path (c_path.take (j + 1)) := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  let p := a_path.length; let q := b_path.length
  let cj := c_path[j]'(by omega)
  let iu := tb.idxA i hi; let iv := tb.idxC j (by omega)
  have hiv_get : W.outerCycle.get iv = cj := tb.get_idxC j (by omega)
  have hiv_val : iv.val = (p - 1) + (q - 1) + j := by
    simp only [iv, IsThreeBoundary.idxC]; exact Nat.mod_eq_of_lt (by omega)
  have hd_uv : outerDist iu iv = (p - 1 - i) + (q - 1) + j := by
    unfold outerDist; rw [hiv_val]; simp only [iu, IsThreeBoundary.idxA]
    have : p - 1 + (q - 1) + j + W.outerCycle.length - i =
        ((p - 1 - i) + (q - 1) + j) + W.outerCycle.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let a2' := cj :: a_path.drop i; let b2' := b_path; let c2' := c_path.take (j + 1)
  have hW1_len : W1.outerCycle.length = (p - 1 - i) + (q - 1) + j + 1 := by
    rw [hW1_outer, W.outerArc_length, hd_uv]
  have hT2_outer : T2.outerCycle = a2'.dropLast ++ b2'.dropLast ++ c2'.dropLast := by
    apply List.ext_getElem
    · simp only [hT2_len, hW1_len, List.length_append, List.length_dropLast, List.length_cons,
        List.length_drop, List.length_take, a2', b2', c2']; omega
    · intro m hm1 hm2
      rw [hT2_get m hm1]
      have hm_lt : m < (p - 1 - i) + (q - 1) + j + 1 := by omega
      have hget1 : ∀ k (hk : k < W1.outerCycle.length),
          W1.outerCycle[k]'hk =
          W.outerCycle.get ⟨(iu.val + k) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := by
        intro k hk; simp_rw [hW1_outer]; exact W.outerArc_getElem iu iv k (by rwa [← hW1_outer])
      rw [hget1]
      cases m with
      | zero =>
        have hpos : (W1.outerCycle.length - 1 + 0) % W1.outerCycle.length =
            W1.outerCycle.length - 1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos]
        have hmod : (iu.val + (W1.outerCycle.length - 1)) % W.outerCycle.length = iv.val := by
          rw [hiv_val, Nat.mod_eq_of_lt (by simp only [iu, IsThreeBoundary.idxA]; omega)]
          simp only [iu, IsThreeBoundary.idxA]; omega
        simp_rw [hmod]
        rw [List.getElem_append_left (by simp [a2', b2']; omega),
            List.getElem_append_left (by simp [a2']; omega), List.getElem_dropLast]
        simpa [a2', List.get_eq_getElem] using hiv_get
      | succ m' =>
        have hpos : (W1.outerCycle.length - 1 + (m' + 1)) % W1.outerCycle.length = m' := by
          have : W1.outerCycle.length - 1 + (m' + 1) = m' + W1.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos]
        by_cases h1 : m' + 1 < 1 + (p - 1 - i)
        · have hmod : (iu.val + m') % W.outerCycle.length = i + m' := by
            rw [Nat.mod_eq_of_lt (by simp only [iu, IsThreeBoundary.idxA]; omega)]
            simp only [iu, IsThreeBoundary.idxA]
          simp_rw [hmod]
          rw [List.getElem_append_left (by simp [a2', b2']; omega),
              List.getElem_append_left (by simp [a2']; omega), List.getElem_dropLast]
          simp only [a2', List.getElem_cons_succ, List.getElem_drop]
          have := tb.get_idxA (i + m') (by omega); simpa [IsThreeBoundary.idxA] using this
        · by_cases h2 : m' + 1 < 1 + (p - 1 - i) + (q - 1)
          · have hmod : (iu.val + m') % W.outerCycle.length = p - 1 + (m' - (p - 1 - i)) := by
              rw [Nat.mod_eq_of_lt (by simp only [iu, IsThreeBoundary.idxA]; omega)]
              simp only [iu, IsThreeBoundary.idxA]; omega
            simp_rw [hmod]
            rw [List.getElem_append_left (by simp [a2', b2']; omega),
                List.getElem_append_right (by simp [a2']; omega), List.getElem_dropLast]
            have := tb.get_idxB (m' - (p - 1 - i)) (by omega)
            simp only [IsThreeBoundary.idxB] at this; rw [this]
            simp only [a2', b2', List.length_dropLast, List.length_cons, List.length_drop]
            congr 1; omega
          · have hmod : (iu.val + m') % W.outerCycle.length =
                (p - 1 + (q - 1) + (m' - (p - 1 - i + (q - 1)))) % W.outerCycle.length := by
              congr 1; simp only [iu, IsThreeBoundary.idxA]; omega
            simp_rw [hmod]
            rw [List.getElem_append_right (by simp [a2', b2']; omega),
                List.getElem_dropLast, List.getElem_take]
            have := tb.get_idxC (m' - (p - 1 - i + (q - 1))) (by omega)
            simp only [IsThreeBoundary.idxC] at this; rw [this]
            simp only [a2', b2', List.length_append, List.length_dropLast, List.length_cons,
              List.length_drop]
            congr 1; omega
  exact
    { ha_len := by simp; omega
      hb_len := hb
      hc_len := by simp; omega
      hab_end := by
        simp only [List.length_cons, List.length_drop]
        simp_rw [show a_path.length - i + 1 - 1 = (a_path.length - i - 1) + 1 by omega]
        rw [List.getElem_cons_succ, List.getElem_drop]
        simp_rw [show i + (a_path.length - i - 1) = a_path.length - 1 by omega]
        exact tb.hab_end
      hbc_end := by simp [tb.hbc_end]
      hca_end := by
        simp only [List.length_take, List.getElem_take, List.getElem_cons_zero]
        congr 1; omega
      houter := hT2_outer
      ha_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT2_G] at h; have hW := hW1_le h
        cases i1 with
        | zero =>
          cases i2 with
          | zero => omega
          | succ k =>
            simp only [List.length_cons, List.length_drop, List.getElem_cons_zero,
              List.getElem_cons_succ, List.getElem_drop] at hi2 hW
            exact hmax (i + k) j (by omega) (by omega) hj1 hj ((W.G.adj_comm _ _).mp hW)
        | succ k1 =>
          cases i2 with
          | zero => omega
          | succ k2 =>
            simp only [List.length_cons, List.length_drop, List.getElem_cons_succ,
              List.getElem_drop] at hi2 hW
            exact tb.ha_chordless (i + k1) (i + k2) (by omega) (by omega) hW
      hb_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT2_G] at h; exact tb.hb_chordless i1 i2 hi2 hgap (hW1_le h)
      hc_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT2_G] at h; simp only [List.length_take, List.getElem_take] at hi2 h
        exact tb.hc_chordless i1 i2 (by omega) hgap (hW1_le h) }

theorem prop13_case_13 (W : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi : i < a_path.length)
    (hj1 : 1 ≤ j) (hj : j + 1 < c_path.length)
    (hadj : W.G.Adj (a_path[i]'hi) (c_path[j]'(by omega)))
    (hmax : ∀ (i' j' : ℕ) (_hi_gt : i < i') (hi' : i' < a_path.length)
      (_hj1' : 1 ≤ j') (_hj' : j' + 1 < c_path.length),
      ¬ W.G.Adj (a_path[i']'hi') (c_path[j']'(by omega)))
    (ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
      (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < W.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B) :
    ∃ A B : SimpleGraph (StellVert V), Property13Inv W a_path b_path c_path tb A B := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  let p := a_path.length; let q := b_path.length; let r := c_path.length
  let ai := a_path[i]'hi; let cj := c_path[j]'(by omega)
  let iu := tb.idxA i hi; let iv := tb.idxC j (by omega)
  have hiu_get : W.outerCycle.get iu = ai := tb.get_idxA i hi
  have hiv_get : W.outerCycle.get iv = cj := tb.get_idxC j (by omega)
  have hiv_val : iv.val = (p - 1) + (q - 1) + j := by
    simp only [iv, IsThreeBoundary.idxC]; exact Nat.mod_eq_of_lt (by omega)
  have hiu_val : iu.val = i := rfl
  have hne : iu ≠ iv := fun h => by
    have hval := congrArg Fin.val h; rw [hiu_val, hiv_val] at hval; omega
  have hn1 : cycNext W.houter_len iu ≠ iv := fun h => by
    have hval := congrArg Fin.val h
    simp only [cycNext] at hval; rw [hiu_val, hiv_val, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hn2 : cycNext W.houter_len iv ≠ iu := fun h => by
    have hval := congrArg Fin.val h
    simp only [cycNext] at hval
    by_cases hlt : iv.val + 1 < W.outerCycle.length
    · rw [Nat.mod_eq_of_lt hlt, hiu_val, hiv_val] at hval; dsimp only [p, q] at hval; omega
    · have hwrap : iv.val + 1 = W.outerCycle.length := by rw [hiv_val]; dsimp only [p, q]; omega
      rw [hwrap, Nat.mod_self, hiu_val] at hval; omega
  obtain ⟨W1, W2, hW1_outer, hW2_outer, hW1_le, hW2_le, hsup, hinf, hverts_union, hverts_inter,
    hfaces_disj, hfaces_union, hW1_lt, hW2_lt⟩ :=
    W.splitAlongChord iu iv hne (by rw [hiu_get, hiv_get]; exact hadj) hn1 hn2
  obtain ⟨T1, hT1_V, hT1_G, hT1_F, hT1_num, hT1_len, hT1_get⟩ := exists_rotateOuter W2 (r - 1 - j)
  obtain ⟨T2, hT2_V, hT2_G, hT2_F, hT2_num, hT2_len, hT2_get⟩ :=
    exists_rotateOuter W1 (W1.outerCycle.length - 1)
  let a1' := a_path.take (i + 1); let b1' := [ai, cj]; let c1' := c_path.drop j
  let a2' := cj :: a_path.drop i; let b2' := b_path; let c2' := c_path.take (j + 1)
  have tb1 : IsThreeBoundary T1 a1' b1' c1' :=
    case13_tb1 W W2 T1 tb i j hi1 hi hj1 hj hW2_outer hW2_le hT1_G hT1_len hT1_get
  have tb2 : IsThreeBoundary T2 a2' b2' c2' :=
    case13_tb2 W W1 T2 tb i j hi1 hi hj1 hj hmax hW1_outer hW1_le hT2_G hT2_len hT2_get
  obtain ⟨A1, B1, h1⟩ := ih13 T1 a1' b1' c1' tb1 (hT1_num.symm ▸ hW2_lt)
  obtain ⟨A2, B2, h2⟩ := ih13 T2 a2' b2' c2' tb2 (hT2_num.symm ▸ hW1_lt)
  have hext1 : ExtendableStellation W2.G W2.verts W2.innerFaces A1 B1 := by
    rw [← hT1_G, ← hT1_V, ← hT1_F]; exact h1.hext
  have hext2 : ExtendableStellation W1.G W1.verts W1.innerFaces A2 B2 := by
    rw [← hT2_G, ← hT2_V, ← hT2_F]; exact h2.hext
  let S1 : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  let S2 : Set (StellVert V) := (stellVerts W1.verts W1.innerFaces : Set (StellVert V))
  have hS_union : S1 ∪ S2 = (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [← Finset.coe_union, stellVerts_union, Finset.union_comm W2.verts, hverts_union,
        Finset.union_comm W2.innerFaces, hfaces_union]
  have hS_inter : S1 ∩ S2 = {origVert ai, origVert cj} := by
    rw [← Finset.coe_inter, stellVerts_inter_of_disj_faces hfaces_disj.symm,
        Finset.inter_comm W2.verts, hverts_inter, hiu_get, hiv_get]
    ext x; cases x <;> simp
  have hA1_br_aicj : IsCOGBridge A1 (origVert ai) (origVert cj) := by
    simpa [b1'] using h1.hb_bridges 0 (by simp [b1'])
  have hA2_side_aicj : IsSide A2 (origVert ai) (origVert cj) := by
    have := h2.ha12_side; simpa [a2', ai] using this.symm
  have hext : ExtendableStellation W.G W.verts W.innerFaces (A1 ⊔ A2) (B1 ⊔ B2) := by
    apply hext1.of_union hext2
      (by rw [sup_comm, hsup]) (by rw [Finset.union_comm, hverts_union])
      hfaces_disj.symm (by rw [Finset.union_comm, hfaces_union])
    intro u v h2uv h1uv
    have hinf' : (W1.G ⊓ W2.G).Adj u v := ⟨h1uv, h2uv⟩
    rw [hinf, hiu_get, hiv_get] at hinf'
    have hnodup2 : ([ai, cj] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
      exact ⟨W.G.ne_of_adj hadj, by simp⟩
    rw [pathGraph_adj_iff hnodup2] at hinf'
    rcases hinf' with ⟨k, hk, heq⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => hA2_side_aicj.1, fun _ => hA1_br_aicj.1⟩
    · exact ⟨fun _ => hA2_side_aicj.1.symm, fun _ => hA1_br_aicj.1.symm⟩
  have hA_cog : IsCOG (A1 ⊔ A2) :=
    h1.hA_cog.twoSum_side h2.hA_cog hext1.hsuppA hext2.hsuppA hS_inter.subset
      hA1_br_aicj.isSide hA2_side_aicj
  have hA1_conn : ConnectedOn A1 S1 := by have h0 := h1.hA_conn; rw [hT1_V, hT1_F] at h0; exact h0
  have hA2_conn : ConnectedOn A2 S2 := by have h0 := h2.hA_conn; rw [hT2_V, hT2_F] at h0; exact h0
  have hA_conn : ConnectedOn (A1 ⊔ A2) (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [← hS_union]
    have hai_inter : origVert ai ∈ S1 ∩ S2 := hS_inter.symm ▸ Set.mem_insert _ _
    exact ConnectedOn.of_sup_overlap hA1_conn hA2_conn hai_inter.1 hai_inter.2
  have hB1_2c : HasTwoCompsSep B1 S1 (origVert ai) (origVert cj) := by
    have h0 := h1.hB_2comp; rw [hT1_V, hT1_F] at h0; simpa [b1'] using h0
  have hB2_2c : HasTwoCompsSep B2 S2 (origVert (b_path[0]'(by omega))) (origVert (b_path[q - 1]'(by omega))) := by
    have h0 := h2.hB_2comp; rw [hT2_V, hT2_F] at h0; exact h0
  have hS_inter_rev : S2 ∩ S1 = {origVert ai, origVert cj} := by rw [Set.inter_comm, hS_inter]
  have hB_glue := h2.hB_cog.glue_twoComp_to_twoComp h1.hB_cog hext2.hsuppB hext1.hsuppB
    hS_inter_rev hB2_2c hB1_2c
  refine ⟨A1 ⊔ A2, B1 ⊔ B2, ⟨hext, hA_cog, by rw [sup_comm]; exact hB_glue.1, hA_conn,
    by rw [← hS_union, sup_comm, Set.union_comm]; exact hB_glue.2.1, ?_, ?_, ?_, ?_⟩⟩
  · rw [sup_comm]
    have hs1 : IsSide A1 (origVert (a_path[0]'(by omega))) (origVert (a_path[1]'(by omega))) := by
      have := h1.ha12_side; simpa [a1'] using this
    refine IsSide.twoSum_right_of_ne hext2.hsuppA hext1.hsuppA hS_inter_rev hA1_br_aicj hs1 ?_
    rintro (⟨_, h2'⟩ | ⟨h1', _⟩)
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxA 1 (by omega)).trans ((Sum.inl.inj h2').trans (tb.get_idxC j (by omega)).symm))
      have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA] at hval; rw [hiv_val] at hval; omega
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxA 0 (by omega)).trans ((Sum.inl.inj h1').trans (tb.get_idxC j (by omega)).symm))
      have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA] at hval; rw [hiv_val] at hval; omega
  · intro k hk hk1
    rw [sup_comm]
    by_cases hki : k < i
    · have hbr := h1.ha_bridges k (by simp [a1']; omega) hk1
      simp only [a1', List.getElem_take] at hbr
      exact hB_glue.2.2.2.2.2 _ _ hbr
    · have hbr := h2.ha_bridges (k - i + 1) (by simp [a2']; omega) (by omega)
      simp only [a2', List.getElem_cons_succ, List.getElem_drop] at hbr
      simp_rw [show i + (k - i) = k by omega, show i + (k - i + 1) = k + 1 by omega] at hbr
      exact hB_glue.2.2.2.1 _ _ hbr
  · intro k hk
    rw [sup_comm]
    exact IsCOGBridge.twoSum_left hext2.hsuppA hext1.hsuppA hS_inter_rev hA2_side_aicj.1 hA1_br_aicj
      (h2.hb_bridges k hk)
  · intro k hk
    rw [sup_comm]
    by_cases hkj : k < j
    · have hbr := h2.hc_bridges k (by simp [c2']; omega)
      simp only [c2', List.getElem_take] at hbr
      exact hB_glue.2.2.2.1 _ _ hbr
    · have hbr := h1.hc_bridges (k - j) (by simp [c1']; omega)
      simp only [c1', List.getElem_drop] at hbr
      simp_rw [show j + (k - j) = k by omega, show j + (k - j + 1) = k + 1 by omega] at hbr
      exact hB_glue.2.2.2.2.2 _ _ hbr

end

end OuterplanarPartition
