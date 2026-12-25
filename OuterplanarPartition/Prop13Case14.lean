import OuterplanarPartition.Prop13_14Defs

/-!
# Property 13 Case 1.4 Proofs (`Case_1.4.1` and `Case_1.4.2`)

Handles the adjacent-path reduction when `W` (`3 < W.numEdges`) has no Case 1.1, 1.2, or 1.3 chords:
1. Computes `d_path = [d_1, ..., d_s]` via `W.adjacentPath` and picks minimum `1 ≤ y < p` adjacent
   to `d_s`.
2. Splits `W` along `[a_1, d_s, a_y]` into `W_top` and `T_sub` (proving `Prop14Preconds` for `T_sub`).
3. If `y = 1` (`Case_1.4.1`): `W_top` is a single triangle `(a_1, a_2, d_s)`, glued via
   `glue_bridge_side_fan` + `attachPendantEdge`.
4. If `2 ≤ y` (`Case_1.4.2`): peels the fan around `d_s` in `W_top` via `peelOuterVertexFan`,
   recurses on `T1` (Property 13) and `T_sub` (Property 14), and glues via `glue_bridge_side_fan`,
   `glue_along_bridge_path`, `attachPendantStar`, and `glue_twoComp_to_twoComp`.
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_rotateOuter14 (W : WTriangulation V) (k : ℕ) :
    ∃ T : WTriangulation V,
      T.verts = W.verts ∧ T.G = W.G ∧ T.innerFaces = W.innerFaces ∧ T.numEdges = W.numEdges ∧
      T.outerCycle.length = W.outerCycle.length ∧
      (∀ (m : ℕ) (hm : m < T.outerCycle.length),
        T.outerCycle[m]'hm =
        W.outerCycle[(k + m) % W.outerCycle.length]'(Nat.mod_lt _ (by have := W.houter_len; omega))) :=
  ⟨W.rotateOuter k, W.rotateOuter_verts k, W.rotateOuter_G k, W.rotateOuter_innerFaces k,
    W.rotateOuter_numEdges k, W.rotateOuter_outerCycle_length k,
    fun m hm => W.rotateOuter_outerCycle_getElem k m hm⟩

private lemma exists_mirror_rotateOuter14 (W : WTriangulation V) (k : ℕ) :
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

/-- Helper proving `Prop14Preconds` for `T_sub` extracted in Case 1.4. -/
private lemma case14_preconds (W W_top W2 T_sub : WTriangulation V)
    {a_path b_path c_path : List V} (tb : IsThreeBoundary W a_path b_path c_path)
    (ap : AdjacentPathResult W a_path b_path c_path tb)
    (y : ℕ) (hy1 : 1 ≤ y) (hy : y < a_path.length)
    (hW1_outer : W_top.outerCycle =
      W.outerArc (tb.idxA 0 (by have := tb.ha_len; omega)) (tb.idxA y hy) ++
      [ap.d_path[ap.d_path.length - 1]'(by have := ap.hd_pos; omega)])
    (hW2_outer : W2.outerCycle =
      W.outerArc (tb.idxA y hy) (tb.idxA 0 (by have := tb.ha_len; omega)) ++
      [ap.d_path[ap.d_path.length - 1]'(by have := ap.hd_pos; omega)])
    (_hW1_le : W_top.G ≤ W.G) (hW2_le : W2.G ≤ W.G) (hsup : W_top.G ⊔ W2.G = W.G)
    (hverts_inter : W_top.verts ∩ W2.verts =
      ([a_path[0]'(by have := tb.ha_len; omega),
        ap.d_path[ap.d_path.length - 1]'(by have := ap.hd_pos; omega),
        a_path[y]'hy] : List V).toFinset)
    (hfaces_union : W_top.innerFaces ∪ W2.innerFaces = W.innerFaces)
    (hT_V : T_sub.verts = W2.verts) (hT_G : T_sub.G = W2.G) (hT_F : T_sub.innerFaces = W2.innerFaces)
    (hT_len : T_sub.outerCycle.length = W2.outerCycle.length)
    (hT_get : ∀ (m : ℕ) (hm : m < T_sub.outerCycle.length),
      T_sub.outerCycle[m]'hm =
      W2.outerCycle[(W2.outerCycle.length - 2 + m) % W2.outerCycle.length]'(
        Nat.mod_lt _ (by have := W2.houter_len; omega))) :
    Prop14Preconds T_sub a_path b_path c_path ap.d_path (ap.d_path.length - 1) y := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  have hdp := ap.hd_pos
  let p := a_path.length; let q := b_path.length; let r := c_path.length
  let s := ap.d_path.length
  let a1 := a_path[0]'(by omega); let ds := ap.d_path[s - 1]'(by omega); let ay := a_path[y]'hy
  let iu := tb.idxA 0 (by omega); let iv := tb.idxA y hy
  change W_top.outerCycle = W.outerArc iu iv ++ [ds] at hW1_outer
  change W2.outerCycle = W.outerArc iv iu ++ [ds] at hW2_outer
  change W_top.verts ∩ W2.verts = ([a1, ds, ay] : List V).toFinset at hverts_inter
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp [iu, iv, IsThreeBoundary.idxA] at this; omega
  have hd_uv : outerDist iu iv = y := by
    unfold outerDist; simp only [iu, iv, IsThreeBoundary.idxA, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_vu : outerDist iv iu = (a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1) := by
    have := outerDist_add_symm hne; omega
  have hW2_len : W2.outerCycle.length = (a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1) + 2 := by
    rw [hW2_outer, List.length_append, W.outerArc_length, hd_vu]; simp
  have houter : T_sub.outerCycle =
      [a1] ++ (ap.d_path.drop (s - 1)).reverse ++ (a_path.drop y).dropLast ++
      b_path.dropLast ++ c_path.dropLast := by
    have hdrop_ds : (ap.d_path.drop (s - 1)).reverse = [ds] := by
      apply List.ext_getElem
      · simp [s]; omega
      · intro k hk1 _
        have hk0 : k = 0 := by simp [s] at hk1; omega
        subst hk0
        simp only [List.getElem_reverse, List.length_drop, List.getElem_drop,
          List.getElem_cons_zero, ds, s]
        congr 1; omega
    rw [hdrop_ds]
    apply List.ext_getElem
    · simp only [hT_len, hW2_len, List.length_append, List.length_singleton,
        List.length_dropLast, List.length_drop]; omega
    · intro m hm1 hm2
      rw [hT_get m hm1]
      have hm_lt : m < (a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1) + 2 := by omega
      cases m with
      | zero =>
        have hpos : (W2.outerCycle.length - 2 + 0) % W2.outerCycle.length =
            (a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1) := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hpos, hW2_outer]
        rw [List.getElem_append_left (by rw [W.outerArc_length, hd_vu]; omega), W.outerArc_getElem]
        have hmod : (iv.val + ((a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1))) %
            W.outerCycle.length = 0 := by
          have : iv.val + ((a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1)) =
              W.outerCycle.length := by
            simp only [iv, IsThreeBoundary.idxA]; omega
          rw [this, Nat.mod_self]
        simp_rw [hmod]
        have := tb.get_idxA 0 (by omega); simpa [IsThreeBoundary.idxA, a1] using this
      | succ m1 =>
        cases m1 with
        | zero =>
          have hpos : (W2.outerCycle.length - 2 + 1) % W2.outerCycle.length =
              (a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1) + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp_rw [hpos, hW2_outer]
          rw [List.getElem_append_right (by rw [W.outerArc_length, hd_vu])]
          simp_rw [show (a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1) + 1 -
              (W.outerArc iv iu).length = 0 by rw [W.outerArc_length, hd_vu]; omega]
          simp [ds]
        | succ m2 =>
          have hpos : (W2.outerCycle.length - 2 + (m2 + 1 + 1)) % W2.outerCycle.length = m2 := by
            have : W2.outerCycle.length - 2 + (m2 + 1 + 1) = m2 + W2.outerCycle.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp_rw [hpos, hW2_outer]
          rw [List.getElem_append_left (by rw [W.outerArc_length, hd_vu]; omega), W.outerArc_getElem]
          by_cases h1 : m2 < a_path.length - 1 - y
          · have hmod : (iv.val + m2) % W.outerCycle.length = y + m2 := by
              simp only [iv, IsThreeBoundary.idxA]; exact Nat.mod_eq_of_lt (by omega)
            simp_rw [hmod]
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_dropLast, List.length_drop]; omega),
                List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_dropLast, List.length_drop]; omega),
                List.getElem_append_right (by simp only [List.length_append, List.length_singleton]; omega),
                List.getElem_dropLast, List.getElem_drop]
            have := tb.get_idxA (y + m2) (by omega)
            simp only [IsThreeBoundary.idxA] at this; rw [this]
            rfl
          · by_cases h2 : m2 < (a_path.length - 1 - y) + (b_path.length - 1)
            · have hmod : (iv.val + m2) % W.outerCycle.length = a_path.length - 1 + (m2 - (a_path.length - 1 - y)) := by
                simp only [iv, IsThreeBoundary.idxA]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp_rw [hmod]
              rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_dropLast, List.length_drop]; omega),
                  List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_dropLast, List.length_drop]; omega),
                  List.getElem_dropLast]
              have := tb.get_idxB (m2 - (a_path.length - 1 - y)) (by omega)
              simp only [IsThreeBoundary.idxB] at this; rw [this]
              congr 1; simp only [List.length_append, List.length_singleton, List.length_dropLast, List.length_drop]; omega
            · have hmod : (iv.val + m2) % W.outerCycle.length =
                  (a_path.length - 1 + (b_path.length - 1) +
                    (m2 - ((a_path.length - 1 - y) + (b_path.length - 1)))) % W.outerCycle.length := by
                congr 1; simp only [iv, IsThreeBoundary.idxA]; omega
              simp_rw [hmod]
              rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_dropLast, List.length_drop]; omega),
                  List.getElem_dropLast]
              have := tb.get_idxC (m2 - ((a_path.length - 1 - y) + (b_path.length - 1))) (by omega)
              simp only [IsThreeBoundary.idxC] at this; rw [this]
              congr 1; simp only [List.length_append, List.length_singleton, List.length_dropLast, List.length_drop]; omega
  have hb2_W2 : b_path[1]'(by omega) ∈ W2.verts := by
    apply W2.outerCycle_subset_verts
    rw [hW2_outer, List.mem_toFinset, List.mem_append]
    left
    refine List.mem_iff_getElem.mpr ⟨a_path.length - 1 - y + 1, by rw [W.outerArc_length, hd_vu]; omega, ?_⟩
    rw [W.outerArc_getElem]
    have hmod : (iv.val + (a_path.length - 1 - y + 1)) % W.outerCycle.length = a_path.length - 1 + 1 := by
      simp only [iv, IsThreeBoundary.idxA]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp_rw [hmod]
    exact tb.get_idxB 1 (by omega)
  have hb2_not_P : b_path[1]'(by omega) ∉ ([a1, ds, ay] : List V).toFinset := by
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxB 1 (by omega)).trans (h.trans (tb.get_idxA 0 (by omega)).symm))
      have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA, IsThreeBoundary.idxB] at hval; omega
    · exact ap.hd_not_outer ds (List.getElem_mem _) (h ▸ tb.b_mem_outer 1 (by omega))
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxB 1 (by omega)).trans (h.trans (tb.get_idxA y hy).symm))
      have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA, IsThreeBoundary.idxB] at hval; omega
  have hb2_not_Wtop : b_path[1]'(by omega) ∉ W_top.verts := fun h =>
    hb2_not_P (hverts_inter ▸ Finset.mem_inter.mpr ⟨h, hb2_W2⟩)
  have hd0_face_W2 : ∃ tr ∈ W2.innerFaces,
      tr.1 = {b_path[0]'(by omega), b_path[1]'(by omega), ap.d_path[0]'(by omega)} := by
    obtain ⟨tr, htrW, htr_eq⟩ := ap.hd_start_face
    rw [← hfaces_union, Finset.mem_union] at htrW
    rcases htrW with htop | h2
    · exfalso; exact hb2_not_Wtop (W_top.innerFace_subset_verts htop (by rw [htr_eq]; simp))
    · exact ⟨tr, h2, htr_eq⟩
  have hd0_W2 : ap.d_path[0]'(by omega) ∈ W2.verts := by
    obtain ⟨tr, htr2, htr_eq⟩ := hd0_face_W2
    exact W2.innerFace_subset_verts htr2 (by rw [htr_eq]; simp)
  have hd0_b1_W2 : W2.G.Adj (ap.d_path[0]'(by omega)) (b_path[0]'(by omega)) := by
    obtain ⟨tr, htr2, htr_eq⟩ := hd0_face_W2
    exact W2.innerFace_edges htr2 _ (by rw [htr_eq]; simp) _ (by rw [htr_eq]; simp)
      (W.G.ne_of_adj ap.hd_start_b1).symm
  have hd0_b2_W2 : W2.G.Adj (ap.d_path[0]'(by omega)) (b_path[1]'(by omega)) := by
    obtain ⟨tr, htr2, htr_eq⟩ := hd0_face_W2
    exact W2.innerFace_edges htr2 _ (by rw [htr_eq]; simp) _ (by rw [htr_eq]; simp)
      (W.G.ne_of_adj ap.hd_start_b2).symm
  have hd_not_P : ∀ (k : ℕ) (hk : k < ap.d_path.length - 1),
      ap.d_path[k]'(by omega) ∉ ([a1, ds, ay] : List V).toFinset := by
    intro k hk hmem
    have hdk_not_out : ap.d_path[k]'(by omega) ∉ W.outerCycle :=
      ap.hd_not_outer (ap.d_path[k]'(by omega)) (List.getElem_mem (by omega))
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · exact hdk_not_out (by rw [h]; exact tb.a_mem_outer 0 (by omega))
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp ap.hd_nodup)
        (h : ap.d_path.get ⟨k, by omega⟩ = ap.d_path.get ⟨ap.d_path.length - 1, by omega⟩))
      dsimp at hfin; omega
    · exact hdk_not_out (by rw [h]; exact tb.a_mem_outer y hy)
  have hd_in_W2 : ∀ (k : ℕ) (hk : k < ap.d_path.length), ap.d_path[k]'hk ∈ W2.verts := by
    intro k; induction k with
    | zero => intro _; exact hd0_W2
    | succ m ihm =>
      intro hm
      have hm2 : ap.d_path[m]'(by omega) ∈ W2.verts := ihm (by omega)
      have hm_not_top : ap.d_path[m]'(by omega) ∉ W_top.verts := fun ht =>
        hd_not_P m (by omega) (hverts_inter ▸ Finset.mem_inter.mpr ⟨ht, hm2⟩)
      have hadjW : (W_top.G ⊔ W2.G).Adj (ap.d_path[m]'(by omega)) (ap.d_path[m + 1]'hm) :=
        hsup.symm ▸ ap.hd_adj m hm
      rcases hadjW with h1 | h2
      · exact (hm_not_top (W_top.hsupp h1).1).elim
      · exact (W2.hsupp h2).2
  have hd_not_Wtop : ∀ (k : ℕ) (hk : k < ap.d_path.length - 1), ap.d_path[k]'(by omega) ∉ W_top.verts :=
    fun k hk ht => hd_not_P k hk (hverts_inter ▸ Finset.mem_inter.mpr ⟨ht, hd_in_W2 k (by omega)⟩)
  have ha_mid_not_W2 : ∀ (w : ℕ) (hw1 : 1 ≤ w) (hwy : w < y), a_path[w]'(by omega) ∉ W2.verts := by
    intro w hw1 hwy hw2
    have hw_top : a_path[w]'(by omega) ∈ W_top.verts := by
      apply W_top.outerCycle_subset_verts
      rw [hW1_outer, List.mem_toFinset, List.mem_append]
      left; refine List.mem_iff_getElem.mpr ⟨w, by rw [W.outerArc_length, hd_uv]; omega, ?_⟩
      rw [W.outerArc_getElem]
      have hmod : (iu.val + w) % W.outerCycle.length = w := by
        simp only [iu, IsThreeBoundary.idxA, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp_rw [hmod]; exact tb.get_idxA w (by omega)
    have hmemP : a_path[w]'(by omega) ∈ ([a1, ds, ay] : List V).toFinset :=
      hverts_inter ▸ Finset.mem_inter.mpr ⟨hw_top, hw2⟩
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmemP
    rcases hmemP with h | h | h
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxA w (by omega)).trans (h.trans (tb.get_idxA 0 (by omega)).symm))
      have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA] at hval; omega
    · exact ap.hd_not_outer ds (List.getElem_mem _) (h ▸ tb.a_mem_outer w (by omega))
    · have := (List.nodup_iff_injective_get.mp W.houter_nodup)
        ((tb.get_idxA w (by omega)).trans (h.trans (tb.get_idxA y hy).symm))
      have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA] at hval; omega
  exact
    { ha_len := ha, hb_len := hb, hc_len := hc, hd_pos := hdp
      hx := by omega, hy1 := hy1, hy := hy
      hab_end := tb.hab_end, hbc_end := tb.hbc_end, hca_end := tb.hca_end
      houter := houter, hd_nodup := ap.hd_nodup
      ha_chordless := fun i1 i2 hi2 _ hgap h => tb.ha_chordless i1 i2 hi2 hgap (hW2_le (hT_G ▸ h))
      hb_chordless := fun i1 i2 hi2 hgap h => tb.hb_chordless i1 i2 hi2 hgap (hW2_le (hT_G ▸ h))
      hc_chordless := fun i1 i2 hi2 hgap h => tb.hc_chordless i1 i2 hi2 hgap (hW2_le (hT_G ▸ h))
      hd_chordless := fun i1 i2 hi2 hgap h => ap.hd_chordless i1 i2 hi2 hgap (hW2_le (hT_G ▸ h))
      hd_no_a1_chord := fun k hk h => ap.hd_no_a1_chord k hk (hW2_le (hT_G ▸ h))
      hd_adj := fun k hk => by
        rw [hT_G]
        have hadjW : (W_top.G ⊔ W2.G).Adj (ap.d_path[k]'(by omega)) (ap.d_path[k + 1]'hk) :=
          hsup.symm ▸ ap.hd_adj k hk
        rcases hadjW with h1 | h2
        · exact (hd_not_Wtop k (by omega) (W_top.hsupp h1).1).elim
        · exact h2
      hd_int := fun k hk => by
        refine ⟨hT_V.symm ▸ hd_in_W2 k (by omega), fun hmem => ?_⟩
        rw [houter] at hmem
        simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hmem
        have hdk_not_out : ap.d_path[k]'(by omega) ∉ W.outerCycle :=
          ap.hd_not_outer (ap.d_path[k]'(by omega)) (List.getElem_mem (by omega))
        rcases hmem with (((h1 | h2) | h3) | h4) | h5
        · exact hdk_not_out (by rw [h1]; exact tb.a_mem_outer 0 (by omega))
        · obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp h2
          simp only [List.length_drop, List.getElem_drop] at hm hm_eq
          have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp ap.hd_nodup)
            (hm_eq : ap.d_path.get ⟨s - 1 + m, by dsimp [s]; omega⟩ = ap.d_path.get ⟨k, by omega⟩))
          dsimp [s] at hfin; omega
        · have hsub := List.dropLast_subset _ h3
          obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hsub
          simp only [List.length_drop, List.getElem_drop] at hm hm_eq
          exact hdk_not_out (hm_eq ▸ tb.a_mem_outer (y + m) (by omega))
        · have hsub := List.dropLast_subset _ h4
          obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hsub
          exact hdk_not_out (hm_eq ▸ tb.b_mem_outer m hm)
        · have hsub := List.dropLast_subset _ h5
          obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hsub
          exact hdk_not_out (hm_eq ▸ tb.c_mem_outer m hm)
      hd0_b1 := hT_G.symm ▸ hd0_b1_W2
      hd0_b2 := hT_G.symm ▸ hd0_b2_W2
      hd0_face := hT_F.symm ▸ hd0_face_W2
      hprev_a_nbr := fun k hk => by
        obtain ⟨w, hw, hw_pos, hadjW⟩ := ap.hd_has_a_nbr k (by omega)
        have h2 : W2.G.Adj (ap.d_path[k]'(by omega)) (a_path[w]'hw) := by
          have : (W_top.G ⊔ W2.G).Adj _ _ := hsup.symm ▸ hadjW
          rcases this with h1 | h2
          · exact (hd_not_Wtop k hk (W_top.hsupp h1).1).elim
          · exact h2
        have hwy : y ≤ w := by
          by_contra hlt; push Not at hlt
          exact ha_mid_not_W2 w (by omega) hlt (W2.hsupp h2).2
        exact ⟨w, hw, hwy, hT_G.symm ▸ h2⟩ }

/-- Helper proving `IsThreeBoundary T1 [a_1, a_0] e_nodes.reverse ((a_path.take (y + 1)).tail).reverse`
in Case 1.4.2. -/
private lemma case142_tb1 (W W_top T1_raw T1 : WTriangulation V)
    {a_path b_path c_path : List V} (tb : IsThreeBoundary W a_path b_path c_path)
    (y : ℕ) (hy2 : 2 ≤ y) (hy : y < a_path.length)
    (ds : V) (e_nodes : List V) (he_len3 : 3 ≤ e_nodes.length)
    (he_start : e_nodes[0]'(by omega) = a_path[y]'hy)
    (he_end : e_nodes[e_nodes.length - 1]'(by omega) = a_path[0]'(by have := tb.ha_len; omega))
    (he_chordless : ∀ (a b : ℕ) (hb : b < e_nodes.length) (_hab : a + 2 ≤ b),
      ¬ W_top.G.Adj (e_nodes[a]'(by omega)) (e_nodes[b]'hb))
    (hWtop_outer : W_top.outerCycle =
      W.outerArc (tb.idxA 0 (by have := tb.ha_len; omega)) (tb.idxA y hy) ++ [ds])
    (hWtop_le : W_top.G ≤ W.G)
    (hT1_raw_outer : T1_raw.outerCycle =
      W_top.outerArc (cycNext W_top.houter_len ⟨y + 1, by
        rw [hWtop_outer, List.length_append, W.outerArc_length]
        have hd : outerDist (tb.idxA 0 (by have := tb.ha_len; omega)) (tb.idxA y hy) = y := by
          unfold outerDist; simp only [IsThreeBoundary.idxA, Nat.sub_zero]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := tb.outer_len; have := tb.hb_len; have := tb.hc_len; omega)]
        rw [hd]; simp⟩)
      (cycPrev W_top.houter_len ⟨y + 1, by
        rw [hWtop_outer, List.length_append, W.outerArc_length]
        have hd : outerDist (tb.idxA 0 (by have := tb.ha_len; omega)) (tb.idxA y hy) = y := by
          unfold outerDist; simp only [IsThreeBoundary.idxA, Nat.sub_zero]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := tb.outer_len; have := tb.hb_len; have := tb.hc_len; omega)]
        rw [hd]; simp⟩) ++ pathInterior e_nodes)
    (hT1_raw_G : T1_raw.G = deleteVert W_top.G ds)
    (hT1_G : T1.G = T1_raw.G)
    (hT1_len : T1.outerCycle.length = T1_raw.outerCycle.length)
    (hT1_get : ∀ (m : ℕ) (hm : m < T1.outerCycle.length),
      T1.outerCycle[m]'hm =
      T1_raw.outerCycle[T1_raw.outerCycle.length - 1 -
        ((T1_raw.outerCycle.length - 2 + m) % T1_raw.outerCycle.length)]'(by
        have hlt := Nat.mod_lt (T1_raw.outerCycle.length - 2 + m)
          (by have := T1_raw.houter_len; omega : 0 < T1_raw.outerCycle.length)
        omega)) :
    IsThreeBoundary T1 [a_path[1]'(by omega), a_path[0]'(by have := tb.ha_len; omega)]
      e_nodes.reverse ((a_path.take (y + 1)).tail).reverse := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  let iu := tb.idxA 0 (by omega); let iv := tb.idxA y hy
  change W_top.outerCycle = W.outerArc iu iv ++ [ds] at hWtop_outer
  have hd_uv : outerDist iu iv = y := by
    unfold outerDist; simp only [iu, iv, IsThreeBoundary.idxA, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_len : W_top.outerCycle.length = y + 2 := by
    rw [hWtop_outer, List.length_append, W.outerArc_length, hd_uv]; simp
  let iv_ds : Fin W_top.outerCycle.length := ⟨y + 1, by omega⟩
  have hnext : cycNext W_top.houter_len iv_ds = ⟨0, by omega⟩ := by
    apply Fin.ext; simp only [cycNext, iv_ds, hWtop_len]; rw [Nat.mod_self]
  have hprev : cycPrev W_top.houter_len iv_ds = ⟨y, by omega⟩ := by
    apply Fin.ext; simp only [cycPrev, iv_ds, hWtop_len]
    have : y + 1 + (y + 2) - 1 = y + (y + 2) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_arc : outerDist (cycNext W_top.houter_len iv_ds) (cycPrev W_top.houter_len iv_ds) = y := by
    rw [hnext, hprev]; unfold outerDist; dsimp
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_get_a : ∀ (k : ℕ) (hk : k ≤ y),
      W_top.outerCycle[k]'(by omega) = a_path[k]'(by omega) := fun k hk => by
    simp_rw [hWtop_outer]
    rw [List.getElem_append_left (by rw [W.outerArc_length, hd_uv]; omega), W.outerArc_getElem]
    have hmod : (iu.val + k) % W.outerCycle.length = k := by
      simp only [iu, IsThreeBoundary.idxA, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp_rw [hmod]; exact tb.get_idxA k (by omega)
  have hraw_eq : T1_raw.outerCycle = a_path.take (y + 1) ++ pathInterior e_nodes := by
    change T1_raw.outerCycle = W_top.outerArc (cycNext W_top.houter_len iv_ds)
      (cycPrev W_top.houter_len iv_ds) ++ pathInterior e_nodes at hT1_raw_outer
    rw [hT1_raw_outer]
    congr 1
    apply List.ext_getElem
    · rw [W_top.outerArc_length, hd_arc, List.length_take]; omega
    · intro k hk1 hk2
      rw [W_top.outerArc_getElem, List.getElem_take]
      have hk_le : k ≤ y := by rw [W_top.outerArc_length, hd_arc] at hk1; omega
      have hmod : ((cycNext W_top.houter_len iv_ds).val + k) % W_top.outerCycle.length = k := by
        rw [hnext]; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [List.get_eq_getElem]
      simp_rw [hmod]
      exact hWtop_get_a k hk_le
  have hraw_len : T1_raw.outerCycle.length = y + e_nodes.length - 1 := by
    rw [hraw_eq, List.length_append, List.length_take, pathInterior_length (by omega)]; omega
  let a1' := [a_path[1]'(by omega), a_path[0]'(by omega)]
  let b1' := e_nodes.reverse
  let c1' := ((a_path.take (y + 1)).tail).reverse
  have hT1_outer : T1.outerCycle = a1'.dropLast ++ b1'.dropLast ++ c1'.dropLast := by
    apply List.ext_getElem
    · simp only [hT1_len, hraw_len, List.length_append, List.length_dropLast, List.length_reverse,
        List.length_tail, List.length_take, a1', b1', c1', List.length_cons, List.length_nil]; omega
    · intro m hm1 hm2
      rw [hT1_get m hm1]
      have hm_lt : m < y + e_nodes.length - 1 := by omega
      cases m with
      | zero =>
        have hpos : (T1_raw.outerCycle.length - 2 + 0) % T1_raw.outerCycle.length =
            T1_raw.outerCycle.length - 2 := by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos, show T1_raw.outerCycle.length - 1 - (T1_raw.outerCycle.length - 2) = 1 by omega]
        simp_rw [hraw_eq]
        rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        simp [a1']
      | succ m1 =>
        cases m1 with
        | zero =>
          have hpos : (T1_raw.outerCycle.length - 2 + 1) % T1_raw.outerCycle.length =
              T1_raw.outerCycle.length - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp_rw [hpos, show T1_raw.outerCycle.length - 1 - (T1_raw.outerCycle.length - 1) = 0 by omega]
          simp_rw [hraw_eq]
          rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          rw [List.getElem_append_left (by simp [a1', b1']; omega),
              List.getElem_append_right (by simp [a1']), List.getElem_dropLast, List.getElem_reverse]
          simp only [a1', List.length_dropLast, List.length_cons, List.length_nil, Nat.sub_self,
            Nat.sub_zero]
          exact he_end.symm
        | succ m2 =>
          have hpos : (T1_raw.outerCycle.length - 2 + (m2 + 1 + 1)) % T1_raw.outerCycle.length = m2 := by
            have : T1_raw.outerCycle.length - 2 + (m2 + 1 + 1) = m2 + T1_raw.outerCycle.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp_rw [hpos, hraw_len]
          simp_rw [hraw_eq]
          by_cases h1 : m2 < e_nodes.length - 2
          · rw [List.getElem_append_right (by simp; omega), pathInterior_getElem (by omega)]
            rw [List.getElem_append_left (by simp [a1', b1']; omega),
                List.getElem_append_right (by simp [a1']), List.getElem_dropLast, List.getElem_reverse]
            simp only [a1', List.length_dropLast, List.length_cons, List.length_nil,
              List.length_take]
            congr 1; omega
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            rw [List.getElem_append_right (by simp [a1', b1']; omega),
                List.getElem_dropLast, List.getElem_reverse, List.getElem_tail, List.getElem_take]
            simp only [a1', b1', List.length_append, List.length_dropLast, List.length_cons,
              List.length_nil, List.length_reverse, List.length_tail, List.length_take]
            congr 1; omega
  exact
    { ha_len := by simp
      hb_len := by simp; omega
      hc_len := by simp; omega
      hab_end := by
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one,
          List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_reverse, Nat.sub_zero]
        exact he_end.symm
      hbc_end := by
        simp only [List.length_reverse, List.getElem_reverse, List.length_tail, List.length_take,
          List.getElem_tail, List.getElem_take]
        simp_rw [show e_nodes.length - 1 - (e_nodes.length - 1) = 0 by omega,
          show min (y + 1) a_path.length - 1 - 1 - 0 + 1 = y by omega]
        exact he_start
      hca_end := by
        simp only [List.length_reverse, List.length_tail, List.length_take, List.getElem_reverse,
          List.getElem_tail, List.getElem_take, List.getElem_cons_zero]
        congr 1; omega
      houter := hT1_outer
      ha_chordless := fun i1 i2 hi2 hgap => by simp at hi2; omega
      hb_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT1_G, hT1_raw_G] at h
        simp only [List.length_reverse, List.getElem_reverse] at hi2 h
        exact he_chordless (e_nodes.length - 1 - i2) (e_nodes.length - 1 - i1) (by omega) (by omega)
          ((W_top.G.adj_comm _ _).mp h.1)
      hc_chordless := fun i1 i2 hi2 hgap h => by
        rw [hT1_G, hT1_raw_G] at h
        simp only [List.length_reverse, List.length_tail, List.length_take, List.getElem_reverse,
          List.getElem_tail, List.getElem_take] at hi2 h
        exact tb.ha_chordless (min (y + 1) a_path.length - 1 - 1 - i2 + 1)
          (min (y + 1) a_path.length - 1 - 1 - i1 + 1) (by omega) (by omega)
          ((W.G.adj_comm _ _).mp (hWtop_le h.1)) }

/-- Helper building the fan COG & `ExtendableStellation` for Case 1.4.2 (`t ≥ 2` triangles around `v`
with `e_{t-1} e_t ∈ A`, `v e_t ∈ A`, `ef_{t-1}` capped onto `v e_t`, and `e_{t-1} ef_{t-1} ∈ B`). -/
lemma cappedFan_with_lastSpokeCap_props (v : V) (e_nodes : List V) (ef : List (Tri V))
    (he_len3 : 3 ≤ e_nodes.length) (hef_len : ef.length + 1 = e_nodes.length)
    (he_nodup : e_nodes.Nodup) (hef_nodup : ef.Nodup) (hv_not_e : v ∉ e_nodes)
    (hef_tri : ∀ (k : ℕ) (hk : k < ef.length) (hk1 : k + 1 < e_nodes.length),
      (ef[k]'hk).1 = {e_nodes[k]'(by omega), e_nodes[k + 1]'hk1, v}) :
    let t := ef.length
    let FA : SimpleGraph (StellVert V) :=
      cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega) ⊔
      triangleCap (origVert v) (origVert (e_nodes[t - 1]'(by omega))) (origVert (e_nodes[t]'(by omega))) ⊔
      triangleCap (origVert v) (origVert (e_nodes[t]'(by omega))) (fVert (ef[t - 1]'(by omega)))
    let FB : SimpleGraph (StellVert V) :=
      pendantStar (origVert v) ef (t - 1) (by omega) ⊔
      singleEdgeGraph (origVert (e_nodes[t - 1]'(by omega))) (fVert (ef[t - 1]'(by omega)))
    let Gfan : SimpleGraph V :=
      cappedRimFanBase v e_nodes (t - 1) (by omega) ⊔
      singleEdgeGraph v (e_nodes[t]'(by omega)) ⊔
      singleEdgeGraph (e_nodes[t - 1]'(by omega)) (e_nodes[t]'(by omega))
    let Vfan : Finset V := insert v e_nodes.toFinset
    let Ffan : Finset (Tri V) := ef.toFinset
    ExtendableStellation Gfan Vfan Ffan FA FB ∧
    IsCOG FA ∧
    ConnectedOn FA (stellVerts Vfan Ffan : Set (StellVert V)) ∧
    IsSide FA (origVert v) (origVert (e_nodes[0]'(by omega))) ∧
    FA.Adj (origVert v) (origVert (e_nodes[t]'(by omega))) ∧
    (∀ (k : ℕ) (hk : k + 1 < e_nodes.length),
      FA.Adj (origVert (e_nodes[k]'(by omega))) (origVert (e_nodes[k + 1]'hk))) ∧
    (∀ (x y : V), Gfan.Adj x y ↔
      (∃ (k : ℕ) (hk : k < e_nodes.length), s(x, y) = s(v, e_nodes[k]'hk)) ∨
      (∃ (k : ℕ) (hk : k + 1 < e_nodes.length), s(x, y) = s(e_nodes[k]'(by omega), e_nodes[k + 1]'hk))) := by
  intro t FA FB Gfan Vfan Ffan
  have ht2 : 2 ≤ t := by omega
  obtain ⟨hcog0, hsupp0, hconn0, hside_last0, hside_first0, _, hspokes0, hrims0, _, _⟩ :=
    cappedRimFan_props v e_nodes ef he_nodup hef_nodup hv_not_e (t - 1) (by omega) (by omega)
  have hext0 := cappedRimFan_extendableStellation v e_nodes ef he_nodup hef_nodup hv_not_e hef_tri
    (t - 1) (by omega) (by omega)
  let et1 := e_nodes[t - 1]'(by omega)
  let et := e_nodes[t]'(by omega)
  let ft1 := ef[t - 1]'(by omega)
  have hv_ne_et : v ≠ et := fun h => hv_not_e (h ▸ List.getElem_mem (by omega))
  have het_ne_et1 : et ≠ et1 := fun h => by
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
      (h : e_nodes.get ⟨t, by omega⟩ = e_nodes.get ⟨t - 1, by omega⟩))
    dsimp at hfin; omega
  have het1_ne_v : et1 ≠ v := fun h => hv_not_e (h ▸ List.getElem_mem (by omega))
  have hv_ne_et' : origVert v ≠ origVert et := fun h => hv_ne_et (Sum.inl.inj h)
  have het_ne_et1' : origVert et ≠ origVert et1 := fun h => het_ne_et1 (Sum.inl.inj h)
  have hv_ne_ft1' : origVert v ≠ fVert ft1 := Sum.inl_ne_inr
  have hft1_eq : ft1.1 = {v, et, et1} := by
    have h0 := hef_tri (t - 1) (by omega) (by omega)
    simp_rw [show t - 1 + 1 = t by omega] at h0
    rw [h0]; ext u; simp; tauto
  have htri_last := extendableStellation_singleTri hv_ne_et het_ne_et1 het1_ne_v hft1_eq true true
  -- Combine `hext0` and `htri_last`!
  have hG_comb : cappedRimFanBase v e_nodes (t - 1) (by omega) ⊔
      (singleEdgeGraph v et ⊔ singleEdgeGraph et et1 ⊔ singleEdgeGraph et1 v) = Gfan := by
    have hve_le : singleEdgeGraph et1 v ≤ cappedRimFanBase v e_nodes (t - 1) (by omega) := by
      intro a b hab
      have hsp := hspokes0 (t - 1) (by omega) le_rfl
      have hle : (cappedRimFanBase v e_nodes (t - 1) (by omega)).Adj v et1 := hext0.le_stellation_left hsp
      rcases hab.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hle.symm
      · exact hle
    rw [singleEdgeGraph_comm et et1]
    calc cappedRimFanBase v e_nodes (t - 1) (by omega) ⊔
          (singleEdgeGraph v et ⊔ singleEdgeGraph et1 et ⊔ singleEdgeGraph et1 v)
        = (cappedRimFanBase v e_nodes (t - 1) (by omega) ⊔ singleEdgeGraph et1 v) ⊔
          singleEdgeGraph v et ⊔ singleEdgeGraph et1 et := by ac_rfl
      _ = Gfan := by rw [sup_eq_left.mpr hve_le]
  have hV_comb : cappedRimFanBaseVerts v e_nodes (t - 1) ∪ {v, et, et1} = Vfan := by
    ext u; simp only [cappedRimFanBaseVerts, Vfan, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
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
  have hF_comb : cappedRimFanFaces ef (t - 1) ∪ {ft1} = Ffan := by
    ext f; simp only [cappedRimFanFaces, Ffan, Finset.mem_union, Finset.mem_singleton,
      List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨t - 1, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases h : k = t - 1
      · subst h; exact Or.inr rfl
      · exact Or.inl ⟨k, by omega, rfl⟩
  have hext_fan : ExtendableStellation Gfan Vfan Ffan FA FB := by
    have hcomb := hext0.of_union htri_last hG_comb hV_comb hF_disj hF_comb (by
      intro a b h1 h2
      have hB0 : ¬ (pendantStar (origVert v) ef (t - 1) (by omega)).Adj (origVert a) (origVert b) := by
        have hno : ∀ (n : ℕ) (hn : n ≤ ef.length), ¬ (pendantStar (origVert v) ef n hn).Adj (origVert a) (origVert b) := by
          intro n; induction n with
          | zero => intro _ h; exact h
          | succ q ihq =>
            intro hq h; rcases h with h1' | h2'
            · exact ihq (by omega) h1'
            · rcases h2'.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Sum.inl_ne_inr h
        exact hno (t - 1) (by omega)
      have hB1 : ¬ (singleEdgeGraph (origVert et1) (fVert ft1) ⊔
          (if true then ⊥ else singleEdgeGraph (origVert et) (origVert et1)) ⊔
          (if true then ⊥ else singleEdgeGraph (origVert et1) (origVert v))).Adj
          (origVert a) (origVert b) := by simp [singleEdgeGraph]
      exact ⟨fun _ => (htri_last.adj_orig_iff_not_right h2).mpr hB1,
             fun _ => (hext0.adj_orig_iff_not_right h1).mpr hB0⟩)
    have hA_eq : cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega) ⊔
        (singleEdgeGraph (origVert v) (origVert et) ⊔ triangleCap (origVert v) (origVert et) (fVert ft1) ⊔
          singleEdgeGraph (origVert et) (origVert et1) ⊔ singleEdgeGraph (origVert et1) (origVert v)) = FA := by
      have hve_le : singleEdgeGraph (origVert et1) (origVert v) ≤
          cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega) := by
        intro x y hxy
        have hsp := hspokes0 (t - 1) (by omega) le_rfl
        rcases hxy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hsp.symm
        · exact hsp
      simp only [FA, triangleCap, et1, et, ft1]
      rw [singleEdgeGraph_comm (origVert e_nodes[t]) (origVert e_nodes[t - 1])]
      calc cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega) ⊔
            (singleEdgeGraph (origVert v) (origVert e_nodes[t]) ⊔
              (singleEdgeGraph (origVert v) (fVert ef[t - 1]) ⊔ singleEdgeGraph (origVert e_nodes[t]) (fVert ef[t - 1])) ⊔
              singleEdgeGraph (origVert e_nodes[t - 1]) (origVert e_nodes[t]) ⊔
              singleEdgeGraph (origVert e_nodes[t - 1]) (origVert v))
          = (cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega) ⊔
              singleEdgeGraph (origVert e_nodes[t - 1]) (origVert v)) ⊔
            (singleEdgeGraph (origVert v) (origVert e_nodes[t]) ⊔
              singleEdgeGraph (origVert e_nodes[t - 1]) (origVert e_nodes[t])) ⊔
            (singleEdgeGraph (origVert v) (fVert ef[t - 1]) ⊔
              singleEdgeGraph (origVert e_nodes[t]) (fVert ef[t - 1])) := by ac_rfl
        _ = _ := by rw [sup_eq_left.mpr hve_le]
    have hB_eq : pendantStar (origVert v) ef (t - 1) (by omega) ⊔
        (singleEdgeGraph (origVert et1) (fVert ft1) ⊔ ⊥ ⊔ ⊥) = FB := by
      simp [FB, et1, ft1]
    simp only [↓reduceIte] at hcomb
    change ExtendableStellation Gfan Vfan Ffan
      (cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega) ⊔
        (singleEdgeGraph (origVert v) (origVert et) ⊔ triangleCap (origVert v) (origVert et) (fVert ft1) ⊔
          singleEdgeGraph (origVert et) (origVert et1) ⊔ singleEdgeGraph (origVert et1) (origVert v)))
      (pendantStar (origVert v) ef (t - 1) (by omega) ⊔
        (singleEdgeGraph (origVert et1) (fVert ft1) ⊔ ⊥ ⊔ ⊥)) at hcomb
    rwa [hA_eq, hB_eq] at hcomb
  -- Build `FA` COG + `ConnectedOn` + `IsSide v e_0` in 2 `attachTriangle_cap` steps!
  let S0 := cappedRimFanVerts v e_nodes ef (t - 1)
  have het_not_S0 : origVert et ∉ S0 := by
    rintro ((h | ⟨k, hk, hkt, h⟩) | ⟨k, hk, _, h⟩)
    · exact hv_ne_et (Sum.inl.inj h).symm
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
        (Sum.inl.inj h : e_nodes.get ⟨t, by omega⟩ = e_nodes.get ⟨k, hk⟩))
      dsimp at hfin; omega
    · exact Sum.inl_ne_inr h
  have hstep1 := hcog0.attachTriangle_cap hsupp0 hside_last0 het_not_S0
  let F1 := cappedRimFan v e_nodes ef (t - 1) (by omega) (by omega) ⊔
    triangleCap (origVert v) (origVert et1) (origVert et)
  let S1 := S0 ∪ {origVert et}
  have hv_S0 : origVert v ∈ S0 := Or.inl (Or.inl rfl)
  have het1_S0 : origVert et1 ∈ S0 := Or.inl (Or.inr ⟨t - 1, by omega, le_rfl, rfl⟩)
  have hsupp1 : SupportedOn F1 S1 := fun x y h => by
    rcases h with h | h
    · exact ⟨Or.inl (hsupp0 h).1, Or.inl (hsupp0 h).2⟩
    · exact triangleCap_supportedOn (Or.inl hv_S0) (Or.inl het1_S0) (Or.inr rfl) h
  have hft1_not_S1 : fVert ft1 ∉ S1 := by
    rintro (((h | ⟨k, hk, _, h⟩) | ⟨k, hk, hkt, h⟩) | h)
    · exact Sum.inr_ne_inl h
    · exact Sum.inr_ne_inl h
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hef_nodup)
        (Sum.inr.inj h : ef.get ⟨t - 1, by omega⟩ = ef.get ⟨k, hk⟩))
      dsimp at hfin; omega
    · exact Sum.inr_ne_inl h
  have hstep2 := hstep1.1.attachTriangle_cap hsupp1 hstep1.2.1 hft1_not_S1
  have hS_eq : S1 ∪ {fVert ft1} = (stellVerts Vfan Ffan : Set (StellVert V)) := by
    rw [show S1 = (stellVerts (cappedRimFanBaseVerts v e_nodes (t - 1)) (cappedRimFanFaces ef (t - 1)) : Set (StellVert V)) ∪ {origVert et} by
      simp only [S1, S0, cappedRimFanVerts_eq_stellVerts v e_nodes ef (t - 1) (by omega) (by omega)]]
    ext x; cases x with
    | inl u =>
      simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, origVert_mem_stellVerts,
        reduceCtorEq, or_false, Sum.inl.injEq, cappedRimFanBaseVerts, Vfan, Finset.mem_insert,
        List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
      constructor
      · rintro ((rfl | ⟨k, hk, rfl⟩) | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨k, by omega, rfl⟩
        · exact Or.inr ⟨t, by omega, rfl⟩
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · by_cases h : k = t
          · subst h; exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)
    | inr f =>
      simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, fVert_mem_stellVerts,
        reduceCtorEq, or_false, Sum.inr.injEq, cappedRimFanFaces, Ffan,
        List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
      constructor
      · rintro (⟨k, hk, rfl⟩ | rfl)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨t - 1, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases h : k = t - 1
        · subst h; exact Or.inr rfl
        · exact Or.inl ⟨k, by omega, rfl⟩
  have hconn_FA : ConnectedOn FA (stellVerts Vfan Ffan : Set (StellVert V)) := by
    rw [← hS_eq]
    have htri1 : ConnectedOn (triangleCap (origVert v) (origVert et1) (origVert et)) {origVert v, origVert et} := by
      refine ⟨⟨origVert v, Or.inl rfl⟩, fun x hx y hy => ?_⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Reachable.rfl
      · exact SimpleGraph.Adj.reachable (show (triangleCap _ _ _).Adj _ _ from Or.inl (singleEdgeGraph_self_adj hv_ne_et'))
      · exact SimpleGraph.Adj.reachable (show (triangleCap _ _ _).Adj _ _ from Or.inl (singleEdgeGraph_self_adj hv_ne_et').symm)
      · exact Reachable.rfl
    have hconn1 : ConnectedOn F1 S1 := by
      have hEq : S1 = S0 ∪ {origVert v, origVert et} := by
        ext z; simp only [S1, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
        constructor
        · rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr rfl)
        · rintro (h | rfl | rfl); exact Or.inl h; exact Or.inl hv_S0; exact Or.inr rfl
      rw [hEq]; exact ConnectedOn.of_sup_overlap hconn0 htri1 hv_S0 (Or.inl rfl)
    have htri2 : ConnectedOn (triangleCap (origVert v) (origVert et) (fVert ft1)) {origVert v, fVert ft1} := by
      refine ⟨⟨origVert v, Or.inl rfl⟩, fun x hx y hy => ?_⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Reachable.rfl
      · exact SimpleGraph.Adj.reachable (show (triangleCap _ _ _).Adj _ _ from Or.inl (singleEdgeGraph_self_adj hv_ne_ft1'))
      · exact SimpleGraph.Adj.reachable (show (triangleCap _ _ _).Adj _ _ from Or.inl (singleEdgeGraph_self_adj hv_ne_ft1').symm)
      · exact Reachable.rfl
    have hEq2 : S1 ∪ {fVert ft1} = S1 ∪ {origVert v, fVert ft1} := by
      ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr rfl)
      · rintro (h | rfl | rfl); exact Or.inl h; exact Or.inl (Or.inl hv_S0); exact Or.inr rfl
    rw [hEq2]; exact ConnectedOn.of_sup_overlap hconn1 htri2 (Or.inl hv_S0) (Or.inl rfl)
  have hside_e0 : IsSide FA (origVert v) (origVert (e_nodes[0]'(by omega))) := by
    have hs1 : IsSide F1 (origVert v) (origVert (e_nodes[0]'(by omega))) := by
      apply hstep1.2.2.2.1 _ _ hside_first0
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
          (Sum.inl.inj h : e_nodes.get ⟨0, by omega⟩ = e_nodes.get ⟨t - 1, by omega⟩))
        dsimp at hfin; omega
      · exact hv_not_e (Sum.inl.inj h ▸ List.getElem_mem (by omega))
    apply hstep2.2.2.2.1 _ _ hs1
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
        (Sum.inl.inj h : e_nodes.get ⟨0, by omega⟩ = e_nodes.get ⟨t, by omega⟩))
      dsimp at hfin; omega
    · exact hv_not_e (Sum.inl.inj h ▸ List.getElem_mem (by omega))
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
        constructor
        · intro h; exact ⟨0, hm, rfl, Sym2.eq_iff.mpr h⟩
        · rintro ⟨k, hk, rfl, he⟩; exact Sym2.eq_iff.mp he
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
          have he := Sym2.eq_iff.mpr h2
          simp_rw [show t - 1 + 1 = t by omega]; exact he⟩
    · rintro (⟨k, hk, he⟩ | ⟨k, hk, he⟩)
      · by_cases h : k = t
        · subst h; exact Or.inl (Or.inr (Sym2.eq_iff.mp he))
        · exact Or.inl (Or.inl (Or.inl ⟨k, hk, by omega, he⟩))
      · by_cases h : k = t - 1
        · subst h
          simp_rw [show t - 1 + 1 = t by omega] at he
          exact Or.inr (Sym2.eq_iff.mp he)
        · exact Or.inl (Or.inl (Or.inr ⟨k, hk, by omega, he⟩))
  refine ⟨hext_fan, hstep2.1, hconn_FA, hside_e0,
    Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj hv_ne_et'))), ?_, hGfan_adj⟩
  intro k hk
  by_cases h : k = t - 1
  · subst h
    have heq : e_nodes[t - 1 + 1]'hk = et := by congr 1; omega
    rw [heq]; exact Or.inl (Or.inr (Or.inr (singleEdgeGraph_self_adj het_ne_et1'.symm)))
  · exact Or.inl (Or.inl (hrims0 k hk (by omega)))

/-! ### Case 1.4.1 (`y = 1`) and Case 1.4.2 (`2 ≤ y`) Standalone Lemmas -/

private lemma prop13_case_141 (W W_top W2 T_sub : WTriangulation V)
    {a_path b_path c_path d_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (hdp : 1 ≤ d_path.length)
    (hds_not_out : d_path[d_path.length - 1]'(by omega) ∉ W.outerCycle)
    (hds_a1 : W.G.Adj (d_path[d_path.length - 1]'(by omega)) (a_path[0]'(by have := tb.ha_len; omega)))
    (hds_a2 : W.G.Adj (d_path[d_path.length - 1]'(by omega)) (a_path[1]'(by have := tb.ha_len; omega)))
    (hW1_outer : W_top.outerCycle =
      W.outerArc (tb.idxA 0 (by have := tb.ha_len; omega)) (tb.idxA 1 (by have := tb.ha_len; omega)) ++
      [d_path[d_path.length - 1]'(by omega)])
    (hsup : W_top.G ⊔ W2.G = W.G)
    (hinf : W_top.G ⊓ W2.G = pathGraph [a_path[0]'(by have := tb.ha_len; omega),
      d_path[d_path.length - 1]'(by omega), a_path[1]'(by have := tb.ha_len; omega)])
    (hverts_union : W_top.verts ∪ W2.verts = W.verts)
    (hverts_inter : W_top.verts ∩ W2.verts =
      ([a_path[0]'(by have := tb.ha_len; omega),
        d_path[d_path.length - 1]'(by omega), a_path[1]'(by have := tb.ha_len; omega)] : List V).toFinset)
    (hfaces_disj : Disjoint W_top.innerFaces W2.innerFaces)
    (hfaces_union : W_top.innerFaces ∪ W2.innerFaces = W.innerFaces)
    (hT_V : T_sub.verts = W2.verts) (hT_G : T_sub.G = W2.G) (hT_F : T_sub.innerFaces = W2.innerFaces)
    (pre : Prop14Preconds T_sub a_path b_path c_path d_path (d_path.length - 1) 1)
    {A' B' : SimpleGraph (StellVert V)}
    (h' : Property14Inv T_sub a_path b_path c_path d_path (d_path.length - 1) 1 pre A' B') :
    ∃ A B : SimpleGraph (StellVert V), Property13Inv W a_path b_path c_path tb A B := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  let a1 := a_path[0]'(by omega); let a2 := a_path[1]'(by omega)
  let ds := d_path[d_path.length - 1]'(by omega)
  let P : List V := [a1, ds, a2]
  have ha1_a2 : W.G.Adj a1 a2 := tb.a_adj 0 (by omega)
  have ha2_ds : W.G.Adj a2 ds := (W.G.adj_comm _ _).mp hds_a2
  have ha1_ne_a2 : a1 ≠ a2 := W.G.ne_of_adj ha1_a2
  have ha2_ne_ds : a2 ≠ ds := W.G.ne_of_adj ha2_ds
  have hds_ne_a1 : ds ≠ a1 := W.G.ne_of_adj hds_a1
  have ha1_ne_ds : a1 ≠ ds := hds_ne_a1.symm
  have hP_nodup : P.Nodup := by simp [P, ha1_ne_ds, ha1_ne_a2, ha2_ne_ds.symm]
  have hd_uv : outerDist (tb.idxA 0 (by omega)) (tb.idxA 1 (by omega)) = 1 := by
    unfold outerDist; simp only [IsThreeBoundary.idxA, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_tri : W_top.outerCycle = [a1, a2, ds] := by
    rw [hW1_outer]
    apply List.ext_getElem
    · simp [W.outerArc_length, hd_uv]
    · intro m hm1 _
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by simp [W.outerArc_length, hd_uv] at hm1; omega
      rcases hm_cases with rfl | rfl | rfl
      · rw [List.getElem_append_left (by rw [W.outerArc_length, hd_uv]; omega), W.outerArc_getElem]
        have hmod : ((tb.idxA 0 (by omega)).val + 0) % W.outerCycle.length = 0 := by simp [IsThreeBoundary.idxA]
        simp_rw [hmod]; exact tb.get_idxA 0 (by omega)
      · rw [List.getElem_append_left (by rw [W.outerArc_length, hd_uv]; omega), W.outerArc_getElem]
        have hmod : ((tb.idxA 0 (by omega)).val + 1) % W.outerCycle.length = 1 := by
          simp only [IsThreeBoundary.idxA, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        simp_rw [hmod]; exact tb.get_idxA 1 (by omega)
      · rw [List.getElem_append_right (by rw [W.outerArc_length, hd_uv])]
        simp [W.outerArc_length, hd_uv, ds]
  let f : Tri V := mkTri ha1_ne_a2 hds_ne_a1.symm ha2_ne_ds
  have hf_eq : f.1 = {a1, a2, ds} := rfl
  have hf_W : f ∈ W.innerFaces := W.no_sep3_mem_innerFaces ha1_a2 ha2_ds hds_a1 (fun h => by
    have : ds ∈ W.outerCycle.toFinset := h ▸ by simp
    exact hds_not_out (List.mem_toFinset.mp this))
  have hf_Wtop : f ∈ W_top.innerFaces := by
    rw [← hfaces_union, Finset.mem_union] at hf_W
    rcases hf_W with h1 | h2
    · exact h1
    · exfalso
      have hW2_a12 : W2.G.Adj a1 a2 := W2.innerFace_edges h2 a1 (by rw [hf_eq]; simp) a2 (by rw [hf_eq]; simp) ha1_ne_a2
      have hW1_a12 : W_top.G.Adj a1 a2 := by
        have hlen3 : W_top.outerCycle.length = 3 := by rw [hWtop_tri]; rfl
        have := W_top.houter_adj ⟨0, by omega⟩
        have hn : cycNext W_top.houter_len ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
          Fin.ext (by simp [cycNext, hlen3])
        rw [hn] at this; simpa [List.get_eq_getElem, hWtop_tri] using this
      have hinf_a12 : (pathGraph P).Adj a1 a2 := hinf ▸ ⟨hW1_a12, hW2_a12⟩
      rw [pathGraph_adj_iff hP_nodup] at hinf_a12
      rcases hinf_a12 with ⟨k, hk, heq⟩
      have hk_cases : k = 0 ∨ k = 1 := by simp [P] at hk; omega
      rcases hk_cases with rfl | rfl
      · simp only [P] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact ha2_ne_ds h
        · exact ha1_ne_ds h
      · simp only [P] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha1_ne_ds h
        · exact ha2_ne_ds h
  obtain ⟨_, hWtop_verts, hWtop_faces, hWtop_G⟩ := W_top.K3_of_innerFace_eq_outer hWtop_tri hf_Wtop hf_eq
  have hf_eq' : f.1 = {a1, ds, a2} := by
    rw [hf_eq]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  let GA : SimpleGraph (StellVert V) :=
    singleEdgeGraph (origVert ds) (origVert a2) ⊔
    triangleCap (origVert ds) (origVert a2) (origVert a1) ⊔
    triangleCap (origVert a1) (origVert ds) (fVert f)
  let GB : SimpleGraph (StellVert V) := singleEdgeGraph (origVert a2) (fVert f)
  have hGA_eq_tri : GA = singleEdgeGraph (origVert a1) (origVert ds) ⊔
      triangleCap (origVert a1) (origVert ds) (fVert f) ⊔
      singleEdgeGraph (origVert ds) (origVert a2) ⊔
      singleEdgeGraph (origVert a2) (origVert a1) := by
    simp only [GA, triangleCap]
    rw [singleEdgeGraph_comm (origVert a1) (origVert ds), singleEdgeGraph_comm (origVert a2) (origVert a1)]
    ac_rfl
  have hext' : ExtendableStellation W2.G W2.verts W2.innerFaces A' B' := by
    rw [← hT_G, ← hT_V, ← hT_F]; exact h'.hext
  have hext_top : ExtendableStellation W_top.G W_top.verts W_top.innerFaces GA GB := by
    have htri := extendableStellation_singleTri ha1_ne_ds ha2_ne_ds.symm ha1_ne_a2.symm hf_eq' true true
    dsimp only at htri
    simp only [↓reduceIte, sup_bot_eq] at htri
    have hV_eq : ({a1, ds, a2} : Finset V) = W_top.verts := by
      rw [hWtop_verts]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    have hG_eq : singleEdgeGraph a1 ds ⊔ singleEdgeGraph ds a2 ⊔ singleEdgeGraph a2 a1 = W_top.G := by
      rw [hWtop_G, singleEdgeGraph_comm a1 ds, singleEdgeGraph_comm ds a2, singleEdgeGraph_comm a2 a1]
      ac_rfl
    rw [hV_eq, hG_eq, ← hWtop_faces, ← hGA_eq_tri] at htri
    exact htri
  have hds_ne_a2' : origVert ds ≠ origVert a2 := fun h => ha2_ne_ds (Sum.inl.inj h).symm
  have ha1_ne_ds' : origVert a1 ≠ origVert ds := fun h => ha1_ne_ds (Sum.inl.inj h)
  have hds_ne_f' : origVert ds ≠ fVert f := Sum.inl_ne_inr
  have hext : ExtendableStellation W.G W.verts W.innerFaces (A' ⊔ GA) (B' ⊔ GB) := by
    apply hext'.of_union hext_top (by rw [sup_comm, hsup])
      (by rw [Finset.union_comm, hverts_union]) hfaces_disj.symm
      (by rw [Finset.union_comm, hfaces_union])
    intro u v h2uv h1uv
    have hinf' : (pathGraph P).Adj u v := hinf ▸ ⟨h1uv, h2uv⟩
    rw [pathGraph_adj_iff hP_nodup] at hinf'
    rcases hinf' with ⟨k, hk, heq⟩
    have hk_cases : k = 0 ∨ k = 1 := by simp [P] at hk; omega
    have hA'_a1ds : A'.Adj (origVert a1) (origVert ds) := h'.ha1_ds_bridge.1
    have hA'_dsa2 : A'.Adj (origVert ds) (origVert a2) := h'.hdx_ay_side.1
    have hGA_a1ds : GA.Adj (origVert a1) (origVert ds) :=
      Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj ha1_ne_ds'.symm).symm))
    have hGA_dsa2 : GA.Adj (origVert ds) (origVert a2) :=
      Or.inl (Or.inl (singleEdgeGraph_self_adj hds_ne_a2'))
    rcases hk_cases with rfl | rfl
    · simp only [P] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => hGA_a1ds, fun _ => hA'_a1ds⟩
      · exact ⟨fun _ => hGA_a1ds.symm, fun _ => hA'_a1ds.symm⟩
    · simp only [P] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => hGA_dsa2, fun _ => hA'_dsa2⟩
      · exact ⟨fun _ => hGA_dsa2.symm, fun _ => hA'_dsa2.symm⟩
  let S' : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  let S_top : Set (StellVert V) := (stellVerts W_top.verts W_top.innerFaces : Set (StellVert V))
  have hS_top_eq : S_top = {origVert a1, origVert a2, origVert ds, fVert f} := by
    simp only [S_top, hWtop_verts, hWtop_faces]; ext x; cases x <;> simp [stellVerts]
  have h0_br := singleEdge_isCOGBridge hds_ne_a2'
  have h0_supp : SupportedOn (singleEdgeGraph (origVert ds) (origVert a2)) {origVert ds, origVert a2} :=
    singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl)
  have ha1_not0 : origVert a1 ∉ ({origVert ds, origVert a2} : Set (StellVert V)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
    rintro (h | h); exact ha1_ne_ds h; exact ha1_ne_a2 h
  have hg1 := (singleEdge_isCOG hds_ne_a2').attachTriangle_cap h0_supp h0_br.isSide ha1_not0
  have hsupp1 : SupportedOn (singleEdgeGraph (origVert ds) (origVert a2) ⊔
      triangleCap (origVert ds) (origVert a2) (origVert a1))
      {origVert a1, origVert a2, origVert ds} := fun x y h => by
    rcases h with h | h
    · exact singleEdgeGraph_supportedOn (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) h
    · exact triangleCap_supportedOn (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) h
  have hf_not1 : fVert f ∉ ({origVert a1, origVert a2, origVert ds} : Set (StellVert V)) := by simp
  have hg2 := hg1.1.attachTriangle_cap hsupp1 hg1.2.1.symm hf_not1
  have hGA_conn : ConnectedOn GA S_top := by
    rw [hS_top_eq]
    have h1a : GA.Adj (origVert ds) (origVert a2) := Or.inl (Or.inl (singleEdgeGraph_self_adj hds_ne_a2'))
    have h1b : GA.Adj (origVert ds) (origVert a1) := Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj ha1_ne_ds'.symm)))
    have h1f : GA.Adj (origVert ds) (fVert f) := Or.inr (Or.inr (singleEdgeGraph_self_adj hds_ne_f'))
    refine ⟨⟨origVert ds, Or.inr (Or.inr (Or.inl rfl))⟩, fun x hx y hy => ?_⟩
    have hr : ∀ z ∈ ({origVert a1, origVert a2, origVert ds, fVert f} : Set (StellVert V)),
        GA.Reachable (origVert ds) z := by
      rintro z (rfl | rfl | rfl | rfl)
      · exact h1b.reachable
      · exact h1a.reachable
      · exact Reachable.rfl
      · exact h1f.reachable
    exact (hr x hx).symm.trans (hr y hy)
  have hGA_side_dsa2 : IsSide GA (origVert ds) (origVert a2) := by
    apply hg2.2.2.2.1 _ _ (hg1.2.2.2.2.2 h0_br)
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact ha1_ne_ds' h.symm
    · exact ha1_ne_a2 (Sum.inl.inj h).symm
  have hGA_side_a1a2 : IsSide GA (origVert a1) (origVert a2) := by
    apply hg2.2.2.2.1 _ _ hg1.2.2.1.symm
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact ha2_ne_ds (Sum.inl.inj h)
    · exact ha1_ne_ds' h
  have hS_union : S' ∪ S_top = (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [← Finset.coe_union, stellVerts_union, Finset.union_comm W2.verts, hverts_union,
        Finset.union_comm W2.innerFaces, hfaces_union]
  have hS_inter : S' ∩ S_top = {origVert a1, origVert ds, origVert a2} := by
    rw [← Finset.coe_inter, stellVerts_inter_of_disj_faces hfaces_disj.symm,
        Finset.inter_comm W2.verts, hverts_inter]
    ext x; cases x <;> simp [a1, a2, ds]
  have hA'_conn : ConnectedOn A' S' := by have h0 := h'.hA_conn; rw [hT_V, hT_F] at h0; exact h0
  have hB'_2c : HasTwoCompsSep B' S' (origVert (b_path[0]'(by omega)))
      (origVert (b_path[b_path.length - 1]'(by omega))) := by
    have h0 := h'.hB_2comp; rw [hT_V, hT_F] at h0; exact h0
  have hA_glue := h'.hA_cog.glue_bridge_side_fan hg2.1 hext'.hsuppA hext_top.hsuppA
    hA'_conn hGA_conn hS_inter h'.ha1_ds_bridge h'.hdx_ay_side
    (Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj ha1_ne_ds'.symm).symm)))
    hGA_side_dsa2 (fun h => ha1_ne_a2 (Sum.inl.inj h).symm)
  have ha2_S' : origVert a2 ∈ S' := (hS_inter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1
  have hf_not_S' : fVert f ∉ S' := fun hf' => by
    simp only [S', Finset.mem_coe, fVert_mem_stellVerts] at hf'
    exact Finset.disjoint_left.mp hfaces_disj hf_Wtop hf'
  have hB_pen := h'.hB_cog.attachPendantEdge hext'.hsuppB ha2_S' hf_not_S'
  have hS_union_B : S' ∪ {origVert a2, fVert f} = (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [← hS_union, hS_top_eq]
    have ha1_S' : origVert a1 ∈ S' := (hS_inter.symm ▸ Set.mem_insert _ _).1
    have hds_S' : origVert ds ∈ S' := (hS_inter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)).1
    ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | rfl | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (h | rfl | rfl | rfl | rfl)
      · exact Or.inl h
      · exact Or.inl ha1_S'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hds_S'
      · exact Or.inr (Or.inr rfl)
  have hS_inter_B : S' ∩ {origVert a2, fVert f} = {origVert a2} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl | rfl⟩; rfl; exact (hf_not_S' hz).elim
    · rintro rfl; exact ⟨ha2_S', Or.inl rfl⟩
  have hB_2comp : HasTwoCompsSep (B' ⊔ GB) (stellVerts W.verts W.innerFaces : Set (StellVert V))
      (origVert (b_path[0]'(by omega))) (origVert (b_path[b_path.length - 1]'(by omega))) := by
    rw [← hS_union_B]
    exact hB'_2c.oneSum_left hext'.hsuppB (singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl))
      hS_inter_B (singleEdge_connectedOn Sum.inl_ne_inr)
  refine ⟨A' ⊔ GA, B' ⊔ GB, ⟨hext, hA_glue.1, hB_pen.1, hS_union ▸ hA_glue.2.1, hB_2comp, ?_, ?_, ?_, ?_⟩⟩
  · apply hA_glue.2.2.1 _ _ hGA_side_a1a2
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
    · exact ha1_ne_ds' h1'
    · exact ha1_ne_a2 (Sum.inl.inj h1')
  · intro k hk hk1; exact hB_pen.2.2.2 _ _ (h'.ha_bridges k hk (by omega))
  · intro k hk
    change ds ∉ W.outerCycle at hds_not_out
    apply hA_glue.2.2.2.2.1 _ _ (h'.hb_bridges k hk)
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hds_not_out (by rw [← Sum.inl.inj h]; exact tb.b_mem_outer (k + 1) hk)
      · exact hds_not_out (by rw [← Sum.inl.inj h]; exact tb.b_mem_outer k (by omega))
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact hds_not_out (by rw [← Sum.inl.inj h]; exact tb.b_mem_outer k (by omega))
      · exact hds_not_out (by rw [← Sum.inl.inj h]; exact tb.b_mem_outer (k + 1) hk)
  · intro k hk; exact hB_pen.2.2.2 _ _ (h'.hc_bridges k hk)

private lemma prop13_case_142 (W W_top W2 T_sub : WTriangulation V)
    {a_path b_path c_path d_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (hdp : 1 ≤ d_path.length)
    (y : ℕ) (hy2 : 2 ≤ y) (hy : y < a_path.length)
    (hds_not_out : d_path[d_path.length - 1]'(by omega) ∉ W.outerCycle)
    (hmin_y : ∀ (k : ℕ) (hk : k < a_path.length), 1 ≤ k → k < y →
      ¬ W.G.Adj (d_path[d_path.length - 1]'(by omega)) (a_path[k]'hk))
    (hW1_outer : W_top.outerCycle =
      W.outerArc (tb.idxA 0 (by have := tb.ha_len; omega)) (tb.idxA y hy) ++
      [d_path[d_path.length - 1]'(by omega)])
    (hW1_le : W_top.G ≤ W.G) (hsup : W_top.G ⊔ W2.G = W.G)
    (hinf : W_top.G ⊓ W2.G = pathGraph [a_path[0]'(by have := tb.ha_len; omega),
      d_path[d_path.length - 1]'(by omega), a_path[y]'hy])
    (hverts_union : W_top.verts ∪ W2.verts = W.verts)
    (hverts_inter : W_top.verts ∩ W2.verts =
      ([a_path[0]'(by have := tb.ha_len; omega),
        d_path[d_path.length - 1]'(by omega), a_path[y]'hy] : List V).toFinset)
    (hfaces_disj : Disjoint W_top.innerFaces W2.innerFaces)
    (hfaces_union : W_top.innerFaces ∪ W2.innerFaces = W.innerFaces)
    (hW1_lt : W_top.numEdges < W.numEdges)
    (hT_V : T_sub.verts = W2.verts) (hT_G : T_sub.G = W2.G) (hT_F : T_sub.innerFaces = W2.innerFaces)
    (pre : Prop14Preconds T_sub a_path b_path c_path d_path (d_path.length - 1) y)
    {A' B' : SimpleGraph (StellVert V)}
    (h' : Property14Inv T_sub a_path b_path c_path d_path (d_path.length - 1) y pre A' B')
    (ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
      (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < W.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B) :
    ∃ A B : SimpleGraph (StellVert V), Property13Inv W a_path b_path c_path tb A B := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  let a1 := a_path[0]'(by omega); let ay := a_path[y]'hy
  let ds := d_path[d_path.length - 1]'(by omega)
  let iu := tb.idxA 0 (by omega); let iv := tb.idxA y hy
  let P : List V := [a1, ds, ay]
  have ha1_ne_ay : a1 ≠ ay := fun h => by
    have := (List.nodup_iff_injective_get.mp W.houter_nodup)
      ((tb.get_idxA 0 (by omega)).trans (h.trans (tb.get_idxA y hy).symm))
    have hval := congrArg Fin.val this; simp only [IsThreeBoundary.idxA] at hval; omega
  change ds ∉ W.outerCycle at hds_not_out
  have ha1_ne_ds : a1 ≠ ds := fun h => hds_not_out (by rw [← h]; exact tb.a_mem_outer 0 (by omega))
  have hds_ne_ay : ds ≠ ay := fun h => hds_not_out (by rw [h]; exact tb.a_mem_outer y hy)
  have hP_nodup : P.Nodup := by simp [P, ha1_ne_ds, ha1_ne_ay, hds_ne_ay]
  change W_top.outerCycle = W.outerArc iu iv ++ [ds] at hW1_outer
  have hd_uv : outerDist iu iv = y := by
    unfold outerDist; simp only [iu, iv, IsThreeBoundary.idxA, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_len : W_top.outerCycle.length = y + 2 := by
    rw [hW1_outer, List.length_append, W.outerArc_length, hd_uv]; simp
  let iv_ds : Fin W_top.outerCycle.length := ⟨y + 1, by omega⟩
  have hds_get : W_top.outerCycle.get iv_ds = ds := by
    simp only [iv_ds, List.get_eq_getElem]; simp_rw [hW1_outer]
    rw [List.getElem_append_right (by rw [W.outerArc_length, hd_uv])]
    simp [W.outerArc_length, hd_uv, ds]
  have hnext_ds : cycNext W_top.houter_len iv_ds = ⟨0, by omega⟩ := by
    apply Fin.ext; simp only [cycNext, iv_ds, hWtop_len]; rw [Nat.mod_self]
  have hprev_ds : cycPrev W_top.houter_len iv_ds = ⟨y, by omega⟩ := by
    apply Fin.ext; simp only [cycPrev, iv_ds, hWtop_len]
    have : y + 1 + (y + 2) - 1 = y + (y + 2) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_get_a : ∀ (k : ℕ) (hk : k ≤ y),
      W_top.outerCycle[k]'(by omega) = a_path[k]'(by omega) := fun k hk => by
    simp_rw [hW1_outer]
    rw [List.getElem_append_left (by rw [W.outerArc_length, hd_uv]; omega), W.outerArc_getElem]
    have hmod : (iu.val + k) % W.outerCycle.length = k := by
      simp only [iu, IsThreeBoundary.idxA, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp_rw [hmod]; exact tb.get_idxA k (by omega)
  have hno_chord_ds : ∀ k : Fin W_top.outerCycle.length,
      W_top.G.Adj (W_top.outerCycle.get iv_ds) (W_top.outerCycle.get k) →
      k = cycPrev W_top.houter_len iv_ds ∨ k = cycNext W_top.houter_len iv_ds := by
    intro k hadj_k
    rw [hds_get] at hadj_k
    by_cases hk0 : k.val = 0
    · right; rw [hnext_ds]; exact Fin.ext hk0
    · by_cases hky : k.val = y
      · left; rw [hprev_ds]; exact Fin.ext hky
      · by_cases hkds : k.val = y + 1
        · exfalso
          have hk_eq : k = iv_ds := Fin.ext hkds
          rw [hk_eq, hds_get] at hadj_k; exact W_top.G.loopless.irrefl ds hadj_k
        · exfalso
          have hk_lt : k.val < y := by have := k.isLt; omega
          have hgk : W_top.outerCycle.get k = a_path[k.val]'(by omega) := hWtop_get_a k.val (by omega)
          rw [hgk] at hadj_k
          exact hmin_y k.val (by omega) (by omega) hk_lt (hW1_le hadj_k)
  obtain ⟨e_nodes, he_len, he_nodup, he_start, he_end, _, he_spoke, he_rim, he_chordless,
    he_all_nbrs, fanFaces, hfanFaces_mem, T1_raw, hT1_raw_outer, hT1_raw_verts, hT1_raw_G,
    hT1_raw_disj, hT1_raw_union, hT1_raw_lt⟩ :=
    W_top.peelOuterVertexFan (by omega) iv_ds hno_chord_ds
  rw [hds_get] at he_spoke he_all_nbrs hfanFaces_mem hT1_raw_verts hT1_raw_G
  have he_start' : e_nodes[0]'(by omega) = ay := by
    rw [he_start, hprev_ds]; exact hWtop_get_a y le_rfl
  have he_end' : e_nodes[e_nodes.length - 1]'(by omega) = a1 := by
    rw [he_end, hnext_ds]; exact hWtop_get_a 0 (by omega)
  have he_len3 : 3 ≤ e_nodes.length := by
    by_contra hlt; push Not at hlt
    have he2 : e_nodes.length = 2 := by omega
    have hrim0 := he_rim 0 (by omega)
    have h0 : e_nodes[0]'(by omega) = ay := he_start'
    have h1 : e_nodes[1]'(by omega) = a1 := by
      have := he_end'; simp_rw [show e_nodes.length - 1 = 1 by omega] at this; exact this
    rw [h0, h1] at hrim0
    exact tb.ha_chordless 0 y hy (by omega) ((W.G.adj_comm _ _).mp (hW1_le hrim0))
  obtain ⟨T1, hT1_V, hT1_G, hT1_F, hT1_num, hT1_len, hT1_get⟩ :=
    exists_mirror_rotateOuter14 T1_raw (T1_raw.outerCycle.length - 2)
  let a1' := [a_path[1]'(by omega), a1]
  let b1' := e_nodes.reverse
  let c1' := ((a_path.take (y + 1)).tail).reverse
  have tb1 : IsThreeBoundary T1 a1' b1' c1' :=
    case142_tb1 W W_top T1_raw T1 tb y hy2 hy ds e_nodes he_len3 he_start' he_end' he_chordless
      hW1_outer hW1_le hT1_raw_outer hT1_raw_G hT1_G hT1_len hT1_get
  obtain ⟨A1, B1, h1⟩ := ih13 T1 a1' b1' c1' tb1 (by rw [hT1_num]; exact lt_trans hT1_raw_lt hW1_lt)
  have hext' : ExtendableStellation W2.G W2.verts W2.innerFaces A' B' := by
    rw [← hT_G, ← hT_V, ← hT_F]; exact h'.hext
  have hext1 : ExtendableStellation T1_raw.G T1_raw.verts T1_raw.innerFaces A1 B1 := by
    rw [← hT1_G, ← hT1_V, ← hT1_F]; exact h1.hext
  let t := e_nodes.length - 1
  have ht2 : 2 ≤ t := by omega
  have hds_not_e : ds ∉ e_nodes := fun h => W_top.G.loopless.irrefl ds ((he_all_nbrs ds).mpr h)
  let ef : List (Tri V) :=
    (List.range t).pmap (fun k hk =>
      have hk' : k + 1 < e_nodes.length := by rw [List.mem_range] at hk; omega
      mkTri (W_top.G.ne_of_adj (he_rim k hk'))
        (W_top.G.ne_of_adj (he_spoke k (by omega))).symm
        (W_top.G.ne_of_adj (he_spoke (k + 1) hk')).symm)
      (fun _ h => h)
  have hef_len : ef.length = t := by simp [ef]
  have hef_tri : ∀ (k : ℕ) (hk : k < ef.length) (hk1 : k + 1 < e_nodes.length),
      (ef[k]'hk).1 = {e_nodes[k]'(by omega), e_nodes[k + 1]'hk1, ds} := fun k hk hk1 => by
    simp [ef, mkTri]
  have hef_nodup : ef.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨k1, hk1⟩ ⟨k2, hk2⟩ hEq
    have h1' : (ef[k1]'hk1).1 = {e_nodes[k1]'(by omega), e_nodes[k1 + 1]'(by omega), ds} :=
      hef_tri k1 hk1 (by omega)
    have h2' : (ef[k2]'hk2).1 = {e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), ds} :=
      hef_tri k2 hk2 (by omega)
    have hset : ({e_nodes[k1]'(by omega), e_nodes[k1 + 1]'(by omega), ds} : Finset V) =
        {e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), ds} := by
      rw [← h1', ← h2']; exact congrArg Subtype.val hEq
    have hinj := List.nodup_iff_injective_get.mp he_nodup
    have hmem1 : e_nodes[k1]'(by omega) ∈ ({e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), ds} : Finset V) :=
      hset ▸ by simp
    have hmem2 : e_nodes[k1 + 1]'(by omega) ∈ ({e_nodes[k2]'(by omega), e_nodes[k2 + 1]'(by omega), ds} : Finset V) :=
      hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hne1 : e_nodes[k1]'(by omega) ≠ ds := fun h => hds_not_e (h ▸ List.getElem_mem _)
    have hne2 : e_nodes[k1 + 1]'(by omega) ≠ ds := fun h => hds_not_e (h ▸ List.getElem_mem _)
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
    · intro hmem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨k, by omega, ?_⟩
      rw [hef_tri k hk (by omega)]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    · rintro ⟨k, hk, htr⟩
      refine List.mem_iff_getElem.mpr ⟨k, by omega, Subtype.ext ?_⟩
      rw [hef_tri k (by omega) hk, htr]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  obtain ⟨hext_fan, hFA_cog, hFA_conn, hFA_side_e0, hFA_adj_et, hFA_rims, hGfan_adj⟩ :=
    cappedFan_with_lastSpokeCap_props ds e_nodes ef he_len3 (by omega) he_nodup hef_nodup hds_not_e hef_tri
  let FA := cappedRimFan ds e_nodes ef (ef.length - 1) (by omega) (by omega) ⊔
    triangleCap (origVert ds) (origVert (e_nodes[ef.length - 1]'(by omega))) (origVert (e_nodes[ef.length]'(by omega))) ⊔
    triangleCap (origVert ds) (origVert (e_nodes[ef.length]'(by omega))) (fVert (ef[ef.length - 1]'(by omega)))
  let FB := pendantStar (origVert ds) ef (ef.length - 1) (by omega) ⊔
    singleEdgeGraph (origVert (e_nodes[ef.length - 1]'(by omega))) (fVert (ef[ef.length - 1]'(by omega)))
  let Gfan := cappedRimFanBase ds e_nodes (ef.length - 1) (by omega) ⊔
    singleEdgeGraph ds (e_nodes[ef.length]'(by omega)) ⊔
    singleEdgeGraph (e_nodes[ef.length - 1]'(by omega)) (e_nodes[ef.length]'(by omega))
  let Vfan : Finset V := insert ds e_nodes.toFinset
  have hVfan_sub : Vfan ⊆ W_top.verts := by
    intro u hu
    simp only [Vfan, Finset.mem_insert, List.mem_toFinset] at hu
    rcases hu with rfl | hu
    · exact W_top.outerCycle_subset_verts (by rw [← hds_get]; exact List.mem_toFinset.mpr (List.get_mem _ _))
    · exact (W_top.hsupp ((he_all_nbrs u).mpr hu)).2
  have hVtop_union : Vfan ∪ T1_raw.verts = W_top.verts := by
    rw [hT1_raw_verts]; ext u
    simp only [Finset.mem_union, Finset.mem_erase, Vfan, Finset.mem_insert]
    constructor
    · rintro (hu | ⟨_, hu⟩); exact hVfan_sub (by simpa [Vfan] using hu); exact hu
    · intro hu; by_cases h : u = ds
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨h, hu⟩
  have hGtop_union : Gfan ⊔ T1_raw.G = W_top.G := by
    ext u v; rw [SimpleGraph.sup_adj, hT1_raw_G]
    change Gfan.Adj u v ∨ (deleteVert W_top.G ds).Adj u v ↔ W_top.G.Adj u v
    rw [hGfan_adj]
    simp only [deleteVert]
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
      by_cases hu : u = ds
      · subst hu
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((he_all_nbrs v).mp huv)
        exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
      · by_cases hv : v = ds
        · subst hv
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((he_all_nbrs u).mp huv.symm)
          exact Or.inl (Or.inl ⟨k, hk, Sym2.eq_swap⟩)
        · exact Or.inr ⟨huv, hu, hv⟩
  have hext_top : ExtendableStellation W_top.G W_top.verts W_top.innerFaces (FA ⊔ A1) (FB ⊔ B1) := by
    rw [hef_toFinset] at hext_fan
    apply hext_fan.of_union hext1 hGtop_union hVtop_union hT1_raw_disj.symm
      (by rw [Finset.union_comm, hT1_raw_union])
    intro u v hfan_uv hT1_uv
    rw [hGfan_adj] at hfan_uv
    rw [hT1_raw_G] at hT1_uv
    rcases hfan_uv with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
    · exfalso; rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT1_uv.2.1 rfl
      · exact hT1_uv.2.2 rfl
    · have hA1_rim : A1.Adj (origVert (e_nodes[k]'(by omega))) (origVert (e_nodes[k + 1]'hk)) := by
        have hbr := h1.hb_bridges (e_nodes.length - 1 - (k + 1)) (by simp [b1']; omega)
        simp only [b1', List.getElem_reverse] at hbr
        simp_rw [show e_nodes.length - 1 - (e_nodes.length - 1 - (k + 1)) = k + 1 by omega,
          show e_nodes.length - 1 - (e_nodes.length - 1 - (k + 1) + 1) = k by omega] at hbr
        exact hbr.1.symm
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => hA1_rim, fun _ => hFA_rims k hk⟩
      · exact ⟨fun _ => hA1_rim.symm, fun _ => (hFA_rims k hk).symm⟩
  have hFA_adj_a1ds : FA.Adj (origVert a1) (origVert ds) := by
    have h : FA.Adj (origVert (e_nodes[ef.length]'(by omega))) (origVert ds) := hFA_adj_et.symm
    have he_t : e_nodes[ef.length]'(by omega) = a1 := by rw [← he_end']; congr 1
    rwa [he_t] at h
  have hext : ExtendableStellation W.G W.verts W.innerFaces ((A' ⊔ FA) ⊔ A1) ((B' ⊔ FB) ⊔ B1) := by
    have hcomb := hext'.of_union hext_top (by rw [sup_comm, hsup])
      (by rw [Finset.union_comm, hverts_union]) hfaces_disj.symm
      (by rw [Finset.union_comm, hfaces_union]) (by
        intro u v h2uv h1uv
        have hinf' : (pathGraph P).Adj u v := hinf ▸ ⟨h1uv, h2uv⟩
        rw [pathGraph_adj_iff hP_nodup] at hinf'
        rcases hinf' with ⟨k, hk, heq⟩
        have hk_cases : k = 0 ∨ k = 1 := by simp [P] at hk; omega
        have hA'_a1ds : A'.Adj (origVert a1) (origVert ds) := h'.ha1_ds_bridge.1
        have hA'_dsay : A'.Adj (origVert ds) (origVert ay) := h'.hdx_ay_side.1
        have hFA_dsay : FA.Adj (origVert ds) (origVert ay) := he_start' ▸ hFA_side_e0.1
        rcases hk_cases with rfl | rfl
        · simp only [P] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun _ => Or.inl hFA_adj_a1ds, fun _ => hA'_a1ds⟩
          · exact ⟨fun _ => Or.inl hFA_adj_a1ds.symm, fun _ => hA'_a1ds.symm⟩
        · simp only [P] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun _ => Or.inl hFA_dsay, fun _ => hA'_dsay⟩
          · exact ⟨fun _ => Or.inl hFA_dsay.symm, fun _ => hA'_dsay.symm⟩)
    have hA_assoc : A' ⊔ (FA ⊔ A1) = (A' ⊔ FA) ⊔ A1 := (sup_assoc _ _ _).symm
    have hB_assoc : B' ⊔ (FB ⊔ B1) = (B' ⊔ FB) ⊔ B1 := (sup_assoc _ _ _).symm
    rw [hA_assoc, hB_assoc] at hcomb
    exact hcomb
  let S' : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  let Sfan : Set (StellVert V) := (stellVerts Vfan fanFaces : Set (StellVert V))
  let S1_raw : Set (StellVert V) := (stellVerts T1_raw.verts T1_raw.innerFaces : Set (StellVert V))
  have hA'_conn : ConnectedOn A' S' := by have h0 := h'.hA_conn; rw [hT_V, hT_F] at h0; exact h0
  have hB'_2c : HasTwoCompsSep B' S' (origVert (b_path[0]'(by omega)))
      (origVert (b_path[b_path.length - 1]'(by omega))) := by
    have h0 := h'.hB_2comp; rw [hT_V, hT_F] at h0; exact h0
  have hFA_supp : SupportedOn FA Sfan := by dsimp only [Sfan]; rw [← hef_toFinset]; exact hext_fan.hsuppA
  have hFA_conn' : ConnectedOn FA Sfan := by dsimp only [Sfan]; rw [← hef_toFinset]; exact hFA_conn
  have hP_inter : W_top.verts ∩ W2.verts = P.toFinset := hverts_inter
  have hS'_inter_Sfan : S' ∩ Sfan = {origVert a1, origVert ds, origVert ay} := by
    have hdisj_f : Disjoint W2.innerFaces fanFaces :=
      Finset.disjoint_of_subset_right (by rw [← hT1_raw_union]; exact Finset.subset_union_right) hfaces_disj.symm
    rw [← Finset.coe_inter, stellVerts_inter_of_disj_faces hdisj_f]
    have hV_inter : W2.verts ∩ Vfan = {a1, ds, ay} := by
      ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu2, huF⟩
        have huP : u ∈ P.toFinset := hP_inter ▸ Finset.mem_inter.mpr ⟨hVfan_sub huF, hu2⟩
        simpa [P] using huP
      · rintro (rfl | rfl | rfl)
        · refine ⟨(Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : a1 ∈ P.toFinset))).2, ?_⟩
          rw [← he_end']; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem _))
        · exact ⟨(Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : ds ∈ P.toFinset))).2, Finset.mem_insert_self _ _⟩
        · refine ⟨(Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : ay ∈ P.toFinset))).2, ?_⟩
          rw [← he_start']; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem _))
    rw [hV_inter]; ext x; cases x <;> simp
  have hA_mid := h'.hA_cog.glue_bridge_side_fan hFA_cog hext'.hsuppA hFA_supp
    hA'_conn hFA_conn' hS'_inter_Sfan h'.ha1_ds_bridge h'.hdx_ay_side
    hFA_adj_a1ds (he_start' ▸ hFA_side_e0) (fun h => ha1_ne_ay (Sum.inl.inj h).symm)
  have hA_mid_supp : SupportedOn (A' ⊔ FA) (S' ∪ Sfan) := fun x y h => by
    rcases h with h | h
    · exact ⟨Or.inl (hext'.hsuppA h).1, Or.inl (hext'.hsuppA h).2⟩
    · exact ⟨Or.inr (hFA_supp h).1, Or.inr (hFA_supp h).2⟩
  have hSmid_inter_S1 : (S' ∪ Sfan) ∩ S1_raw = ((e_nodes.reverse.map origVert).toFinset : Set (StellVert V)) := by
    have hSmid_eq : S' ∪ Sfan = (stellVerts (W2.verts ∪ Vfan) (W2.innerFaces ∪ fanFaces) : Set (StellVert V)) := by
      rw [← Finset.coe_union, stellVerts_union]
    have hdisj_f : Disjoint (W2.innerFaces ∪ fanFaces) T1_raw.innerFaces := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right (by rw [← hT1_raw_union]; exact Finset.subset_union_left)
          hfaces_disj.symm, hT1_raw_disj.symm⟩
    rw [hSmid_eq, ← Finset.coe_inter, stellVerts_inter_of_disj_faces hdisj_f]
    ext x; cases x with
    | inr f => simp
    | inl u =>
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
        exists_eq_right, Finset.mem_inter, Finset.mem_union, List.mem_toFinset, List.mem_map,
        List.mem_reverse, hT1_raw_verts, Finset.mem_erase, Vfan, Finset.mem_insert]
      constructor
      · rintro ⟨hu2 | (rfl | hue), hu_ne, hu_top⟩
        · have huP : u ∈ P.toFinset := hP_inter ▸ Finset.mem_inter.mpr ⟨hu_top, hu2⟩
          simp only [P, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at huP
          rcases huP with rfl | rfl | rfl
          · rw [← he_end']; exact List.getElem_mem _
          · exact (hu_ne rfl).elim
          · rw [← he_start']; exact List.getElem_mem _
        · exact (hu_ne rfl).elim
        · exact hue
      · intro hue
        refine ⟨Or.inr (Or.inr hue), fun h => hds_not_e (h ▸ hue),
          hVfan_sub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hue))⟩
  have hP_nodup_e : (e_nodes.reverse.map origVert).Nodup := List.Nodup.map Sum.inl_injective (List.nodup_reverse.mpr he_nodup)
  have hA_all := hA_mid.1.glue_along_bridge_path h1.hA_cog hA_mid_supp hext1.hsuppA
    (e_nodes.reverse.map origVert) (by simp; omega) hP_nodup_e hSmid_inter_S1
    (fun k hk => by
      simp only [List.length_map, List.length_reverse] at hk
      simp only [List.getElem_map, List.getElem_reverse]
      have hrim := hFA_rims (e_nodes.length - 1 - (k + 1)) (by omega)
      simp_rw [show e_nodes.length - 1 - (k + 1) + 1 = e_nodes.length - 1 - k by omega] at hrim
      exact Or.inr hrim.symm)
    (fun k hk => by
      simp only [List.length_map, List.length_reverse] at hk
      simp only [List.getElem_map]
      exact h1.hb_bridges k (by simpa [b1'] using hk))
  have hS_all_eq : (S' ∪ Sfan) ∪ S1_raw = (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [← Finset.coe_union, stellVerts_union, ← Finset.coe_union, stellVerts_union,
        Finset.union_assoc W2.verts, hVtop_union, Finset.union_comm W2.verts, hverts_union,
        Finset.union_assoc W2.innerFaces, Finset.union_comm fanFaces, hT1_raw_union,
        Finset.union_comm W2.innerFaces, hfaces_union]
  have hA_conn : ConnectedOn ((A' ⊔ FA) ⊔ A1) (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    rw [← hS_all_eq]
    have ha1_inter : origVert a1 ∈ (S' ∪ Sfan) ∩ S1_raw := by
      rw [hSmid_inter_S1]; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_reverse]
      exact ⟨a1, he_end' ▸ List.getElem_mem _, rfl⟩
    exact ConnectedOn.of_sup_overlap hA_mid.2.1 (by have h0 := h1.hA_conn; rw [hT1_V, hT1_F] at h0; exact h0)
      ha1_inter.1 ha1_inter.2
  let BL := B' ⊔ pendantStar (origVert ds) ef (ef.length - 1) (by omega)
  let BR := B1 ⊔ singleEdgeGraph (origVert (e_nodes[ef.length - 1]'(by omega))) (fVert (ef[ef.length - 1]'(by omega)))
  have hB_regroup : (B' ⊔ FB) ⊔ B1 = BL ⊔ BR := by simp only [FB, BL, BR]; ac_rfl
  have hds_S' : origVert ds ∈ S' := (hS'_inter_Sfan.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)).1
  have hef_fresh_S' : ∀ (k : ℕ) (hk : k < ef.length), fVert (ef[k]'hk) ∉ S' := fun k hk hmem => by
    simp only [S', Finset.mem_coe, fVert_mem_stellVerts] at hmem
    have hkf : ef[k]'hk ∈ W_top.innerFaces := by
      rw [← hT1_raw_union]; exact Finset.mem_union_right _ (hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hk))
    exact Finset.disjoint_left.mp hfaces_disj hkf hmem
  have hBL := h'.hB_cog.attachPendantStar hext'.hsuppB hds_S' hB'_2c ef hef_nodup hef_fresh_S'
    (ef.length - 1) (by omega)
  let et1 := e_nodes[ef.length - 1]'(by omega)
  let ft1 := ef[ef.length - 1]'(by omega)
  have het1_S1 : origVert et1 ∈ S1_raw := by
    simp only [S1_raw, Finset.mem_coe, origVert_mem_stellVerts, hT1_raw_verts, Finset.mem_erase]
    exact ⟨fun h => hds_not_e (h ▸ List.getElem_mem _),
      hVfan_sub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem _)))⟩
  have hft1_not_S1 : fVert ft1 ∉ S1_raw := fun hmem => by
    simp only [S1_raw, Finset.mem_coe, fVert_mem_stellVerts] at hmem
    exact Finset.disjoint_left.mp hT1_raw_disj hmem (hef_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _))
  have hBR_pen := h1.hB_cog.attachPendantEdge hext1.hsuppB het1_S1 hft1_not_S1
  have hBR_supp : SupportedOn BR (S1_raw ∪ {fVert ft1}) := fun x y h => by
    rcases h with h | h
    · exact ⟨Or.inl (hext1.hsuppB h).1, Or.inl (hext1.hsuppB h).2⟩
    · exact singleEdgeGraph_supportedOn (Or.inl het1_S1) (Or.inr rfl) h
  have hB1_2c : HasTwoCompsSep B1 S1_raw (origVert a1) (origVert ay) := by
    have h0 := h1.hB_2comp; rw [hT1_V, hT1_F] at h0
    have h00 : b1'[0]'(by simp [b1']; omega) = a1 := by simp [b1', he_end']
    have h0l : b1'[b1'.length - 1]'(by simp [b1']; omega) = ay := by
      simp only [b1', List.length_reverse, List.getElem_reverse]
      simp_rw [show e_nodes.length - 1 - (e_nodes.length - 1) = 0 by omega]; exact he_start'
    rwa [h00, h0l] at h0
  have hBR_2c : HasTwoCompsSep BR (S1_raw ∪ {fVert ft1}) (origVert a1) (origVert ay) := by
    have hU : S1_raw ∪ {fVert ft1} = S1_raw ∪ {origVert et1, fVert ft1} := by
      ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr rfl)
      · rintro (h | rfl | rfl); exact Or.inl h; exact Or.inl het1_S1; exact Or.inr rfl
    have hI : S1_raw ∩ {origVert et1, fVert ft1} = {origVert et1} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, rfl | rfl⟩; rfl; exact (hft1_not_S1 hz).elim
      · rintro rfl; exact ⟨het1_S1, Or.inl rfl⟩
    rw [hU]
    exact hB1_2c.oneSum_left hext1.hsuppB (singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl))
      hI (singleEdge_connectedOn Sum.inl_ne_inr)
  let SL := S' ∪ pendantStarVerts ef (ef.length - 1)
  let SR := S1_raw ∪ {fVert ft1}
  have hSL_inter_SR : SL ∩ SR = {origVert a1, origVert ay} := by
    ext x; cases x with
    | inr f =>
      simp only [SL, SR, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff,
        reduceCtorEq, or_self, iff_false, not_and]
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
        Set.mem_singleton_iff, Set.mem_insert_iff, reduceCtorEq, and_false, exists_false, or_false,
        S', S1_raw, Finset.mem_coe, origVert_mem_stellVerts, hT1_raw_verts, Finset.mem_erase, Sum.inl.injEq]
      constructor
      · rintro ⟨hu2, hu_ne, hu_top⟩
        have huP : u ∈ P.toFinset := hP_inter ▸ Finset.mem_inter.mpr ⟨hu_top, hu2⟩
        simp only [P, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at huP
        rcases huP with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hu_ne rfl).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨(Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : a1 ∈ P.toFinset))).2, ha1_ne_ds,
            (Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : a1 ∈ P.toFinset))).1⟩
        · exact ⟨(Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : ay ∈ P.toFinset))).2, hds_ne_ay.symm,
            (Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : ay ∈ P.toFinset))).1⟩
  have hSL_union_SR : SL ∪ SR = (stellVerts W.verts W.innerFaces : Set (StellVert V)) := by
    ext x; cases x with
    | inl u =>
      simp only [SL, SR, pendantStarVerts, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        reduceCtorEq, and_false, exists_false, or_false, S', S1_raw, Finset.mem_coe,
        origVert_mem_stellVerts, hT1_raw_verts, Finset.mem_erase, ← hverts_union, Finset.mem_union]
      constructor
      · rintro (h | ⟨_, h⟩); exact Or.inr h; exact Or.inl h
      · rintro (h | h)
        · by_cases hu : u = ds
          · subst hu; exact Or.inl (Finset.mem_inter.mp (hP_inter.symm ▸ (by simp [P] : ds ∈ P.toFinset))).2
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
  have hB_glue := hBL.1.glue_twoComp_to_twoComp hBR_pen.1 hBL.2.1 hBR_supp hSL_inter_SR hBL.2.2.1 hBR_2c
  refine ⟨(A' ⊔ FA) ⊔ A1, (B' ⊔ FB) ⊔ B1,
    ⟨hext, hA_all.1, hB_regroup.symm ▸ hB_glue.1, hA_conn,
     by rw [hB_regroup, ← hSL_union_SR]; exact hB_glue.2.1, ?_, ?_, ?_, ?_⟩⟩
  · have hs1 : IsSide A1 (origVert (a_path[0]'(by omega))) (origVert (a_path[1]'(by omega))) := by
      have := h1.ha12_side; simpa [a1'] using this.symm
    apply hA_all.2.2.2.1 _ _ hs1
    rintro ⟨k, hk, heq⟩
    simp only [List.length_map, List.length_reverse] at hk
    simp only [List.getElem_map, List.getElem_reverse] at heq
    have ha2_not_e : a_path[1]'(by omega) ∉ e_nodes := fun hmem => by
      have hadj_a2 := (he_all_nbrs (a_path[1]'(by omega))).mpr hmem
      exact hmin_y 1 (by omega) le_rfl (by omega) (hW1_le hadj_a2)
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
    · exact ha2_not_e (Sum.inl.inj h ▸ List.getElem_mem _)
    · exact ha2_not_e (Sum.inl.inj h ▸ List.getElem_mem _)
  · intro k hk hk1
    rw [hB_regroup]
    by_cases hky : k < y
    · have hbr := h1.hc_bridges (y - 1 - k) (by simp [c1']; omega)
      simp only [c1', List.length_tail, List.length_take, List.getElem_reverse, List.getElem_tail,
        List.getElem_take] at hbr
      simp_rw [show min (y + 1) a_path.length - 1 - 1 - (y - 1 - k) + 1 = k + 1 by omega,
        show min (y + 1) a_path.length - 1 - 1 - (y - 1 - k + 1) + 1 = k by omega] at hbr
      exact hB_glue.2.2.2.2.2 _ _ (hBR_pen.2.2.2 _ _ hbr.symm)
    · exact hB_glue.2.2.2.1 _ _ (hBL.2.2.2.2.1 _ _ (h'.ha_bridges k hk (by omega)))
  · intro k hk
    apply hA_all.2.2.1
    apply hA_mid.2.2.2.2.1 _ _ (h'.hb_bridges k hk)
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hds_not_out (Sum.inl.inj h ▸ tb.b_mem_outer (k + 1) hk)
      · exact hds_not_out (Sum.inl.inj h ▸ tb.b_mem_outer k (by omega))
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact hds_not_out (Sum.inl.inj h ▸ tb.b_mem_outer k (by omega))
      · exact hds_not_out (Sum.inl.inj h ▸ tb.b_mem_outer (k + 1) hk)
  · intro k hk
    rw [hB_regroup]
    exact hB_glue.2.2.2.1 _ _ (hBL.2.2.2.2.1 _ _ (h'.hc_bridges k hk))

/-! ### Main Case 1.4 Theorem (Dispatches to Case 1.4.1 and Case 1.4.2) -/

theorem prop13_case_14 (W : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (hm : 3 < W.numEdges)
    (hno11 : ∀ (j : ℕ) (hj : j + 1 < b_path.length), 0 < j →
      ¬ W.G.Adj (a_path[0]'(by have := tb.ha_len; omega)) (b_path[j]'(by omega)))
    (hno12 : ∀ (i j : ℕ) (hi : i + 1 < a_path.length) (hj : j < b_path.length), 0 < i → 0 < j →
      ¬ W.G.Adj (a_path[i]'(by omega)) (b_path[j]'hj))
    (hno13 : ∀ (i j : ℕ) (hi : i < a_path.length) (hj : j + 1 < c_path.length), 0 < i → 0 < j →
      ¬ W.G.Adj (a_path[i]'hi) (c_path[j]'(by omega)))
    (ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
      (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < W.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B)
    (ih14 : ∀ (T_cur : WTriangulation V) (a' b' c' d' : List V) (x' y' : ℕ)
      (pre' : Prop14Preconds T_cur a' b' c' d' x' y'), T_cur.numEdges < W.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property14Inv T_cur a' b' c' d' x' y' pre' A B) :
    ∃ A B : SimpleGraph (StellVert V), Property13Inv W a_path b_path c_path tb A B := by
  classical
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len; have ho := tb.outer_len
  obtain ⟨ap⟩ : Nonempty (AdjacentPathResult W a_path b_path c_path tb) :=
    ⟨W.adjacentPath tb hm hno11 hno12 hno13⟩
  have hdp : 1 ≤ ap.d_path.length := ap.hd_pos
  let a1 := a_path[0]'(by omega)
  let ds := ap.d_path[ap.d_path.length - 1]'(by omega)
  have hex_y : ∃ k : ℕ, 1 ≤ k ∧ ∃ hk : k < a_path.length, W.G.Adj ds (a_path[k]'hk) := by
    obtain ⟨k, hk, hk0, hadj⟩ := ap.hd_has_a_nbr (ap.d_path.length - 1) (by omega)
    exact ⟨k, by omega, hk, hadj⟩
  obtain ⟨y, hy1, hy, hds_ay, hmin_y⟩ :
      ∃ y : ℕ, 1 ≤ y ∧ ∃ hy : y < a_path.length, W.G.Adj ds (a_path[y]'hy) ∧
        ∀ (k : ℕ) (hk : k < a_path.length), 1 ≤ k → k < y → ¬ W.G.Adj ds (a_path[k]'hk) := by
    refine ⟨Nat.find hex_y, (Nat.find_spec hex_y).1, (Nat.find_spec hex_y).2.1,
      (Nat.find_spec hex_y).2.2, fun k hk hk1 hky hadj => Nat.find_min hex_y hky ⟨hk1, hk, hadj⟩⟩
  let ay := a_path[y]'hy
  let iu := tb.idxA 0 (by omega); let iv := tb.idxA y hy
  have hiu_get : W.outerCycle.get iu = a1 := tb.get_idxA 0 (by omega)
  have hiv_get : W.outerCycle.get iv = ay := tb.get_idxA y hy
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp [iu, iv, IsThreeBoundary.idxA] at this; omega
  have ha1_ne_ay : a1 ≠ ay := fun h => hne ((List.nodup_iff_injective_get.mp W.houter_nodup)
    (hiu_get.trans (h.trans hiv_get.symm)))
  have hds_not_out : ds ∉ W.outerCycle := ap.hd_not_outer ds (List.getElem_mem _)
  have ha1_ne_ds : a1 ≠ ds := fun h => hds_not_out (by rw [← h]; exact tb.a_mem_outer 0 (by omega))
  have hds_ne_ay : ds ≠ ay := fun h => hds_not_out (by rw [h]; exact tb.a_mem_outer y hy)
  let P : List V := [a1, ds, ay]
  have hP_nodup : P.Nodup := by simp [P, ha1_ne_ds, ha1_ne_ay, hds_ne_ay]
  have hP_adj : ∀ (k : ℕ) (hk : k + 1 < P.length), W.G.Adj (P[k]'(by omega)) (P[k + 1]'hk) := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by simp [P] at hk; omega
    rcases hk_cases with rfl | rfl
    · exact (W.G.adj_comm _ _).mp ap.hd_end_a1
    · exact hds_ay
  obtain ⟨W_top, W2, hW1_outer, hW2_outer, hW1_le, hW2_le, hsup, hinf, hverts_union, hverts_inter,
    hfaces_disj, hfaces_union, hW1_lt, hW2_lt⟩ :=
    W.splitAlongPath iu iv hne P (by simp [P]) hP_nodup hiu_get.symm hiv_get.symm hP_adj
      (fun k hk hk0 hk1 => by
        have hk_eq : k = 1 := by simp [P] at hk hk1; omega
        subst hk_eq; exact hds_not_out)
      (fun h => by simp [P] at h)
  have hPint_eq : pathInterior P = [ds] := rfl
  simp only [hPint_eq, List.reverse_singleton] at hW1_outer hW2_outer
  obtain ⟨T_sub, hT_V, hT_G, hT_F, hT_num, hT_len, hT_get⟩ :=
    exists_rotateOuter14 W2 (W2.outerCycle.length - 2)
  have pre : Prop14Preconds T_sub a_path b_path c_path ap.d_path (ap.d_path.length - 1) y :=
    case14_preconds W W_top W2 T_sub tb ap y hy1 hy hW1_outer hW2_outer hW1_le hW2_le hsup
      hverts_inter hfaces_union hT_V hT_G hT_F hT_len hT_get
  obtain ⟨A', B', h'⟩ := ih14 T_sub a_path b_path c_path ap.d_path (ap.d_path.length - 1) y pre
    (hT_num.symm ▸ hW2_lt)
  by_cases hy_eq1 : y = 1
  · subst hy_eq1
    exact prop13_case_141 W W_top W2 T_sub tb hdp hds_not_out ap.hd_end_a1 hds_ay
      hW1_outer hsup hinf hverts_union hverts_inter hfaces_disj hfaces_union
      hT_V hT_G hT_F pre h'
  · exact prop13_case_142 W W_top W2 T_sub tb hdp y (by omega) hy hds_not_out hmin_y
      hW1_outer hW1_le hsup hinf hverts_union hverts_inter hfaces_disj hfaces_union hW1_lt
      hT_V hT_G hT_F pre h' ih13

end

end OuterplanarPartition
