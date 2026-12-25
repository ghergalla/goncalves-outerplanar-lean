import OuterplanarPartition.Prop13_14Defs

/-!
# Property 14: Case 2.1, Shared Case 2.2 Sub-Preconditions, Case 2.2.1, and Case 2.2.2

This module formalizes:
1. `prop14_case_21`: Base case of Property 14 (`x = 0`, `y = a_path.length - 1`), handling both the
   no-`d_1 b_k` chord branch (CCW rotation of `W2`) and the `d_1 b_k` chord branch (mirror +
   rotation of `W2`, with chordlessness proved via `splitAlongChord`).
2. `case22_preconds_same_x`: Shared precondition preservation lemma for `T_sub = T_{d_x a_w}` when
   `z = x` and `y < w < a_path.length` (used by Cases 2.2.1 and 2.2.3).
3. `case22_preconds_prev_x`: Shared precondition preservation lemma for `T_sub = T_{d_{x-1} a_w}`
   when `0 < x`, `z = x - 1`, and `y ≤ w < a_path.length` (used by Cases 2.2.2 and 2.2.4).
4. `prop14_case_221`: Subcase `z = x, w = y + 1` (single triangle `(d_x, a_y, a_{y+1})`).
5. `prop14_case_222`: Subcase `z = x - 1, w = y` (single triangle `(d_x, a_y, d_{x-1})`).
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_rotateOuter21 (W : WTriangulation V) (k : ℕ) :
    ∃ W' : WTriangulation V,
      W'.verts = W.verts ∧ W'.G = W.G ∧ W'.innerFaces = W.innerFaces ∧
      W'.numEdges = W.numEdges ∧ W'.outerCycle.length = W.outerCycle.length ∧
      ∀ (m : ℕ) (hm : m < W'.outerCycle.length),
        W'.outerCycle[m]'hm =
          W.outerCycle[(k + m) % W.outerCycle.length]'(Nat.mod_lt _ (by have := W.houter_len; omega)) :=
  ⟨W.rotateOuter k, W.rotateOuter_verts k, W.rotateOuter_G k, W.rotateOuter_innerFaces k,
    W.rotateOuter_numEdges k, W.rotateOuter_outerCycle_length k,
    fun m hm => W.rotateOuter_outerCycle_getElem k m hm⟩

private lemma exists_mirror_rotateOuter21 (W : WTriangulation V) (k : ℕ) :
    ∃ W' : WTriangulation V,
      W'.verts = W.verts ∧ W'.G = W.G ∧ W'.innerFaces = W.innerFaces ∧
      W'.numEdges = W.numEdges ∧ W'.outerCycle.length = W.outerCycle.length ∧
      ∀ (m : ℕ) (hm : m < W'.outerCycle.length),
        W'.outerCycle[m]'hm =
          W.outerCycle[W.outerCycle.length - 1 - ((k + m) % W.outerCycle.length)]'(by
            have hlt := Nat.mod_lt (k + m) (by have := W.houter_len; omega : 0 < W.outerCycle.length)
            omega) := by
  refine ⟨W.mirror.rotateOuter k, W.mirror_verts, W.mirror_G, (W.mirror.rotateOuter_innerFaces k).trans W.mirror_innerFaces,
    W.mirror_numEdges, by rw [WTriangulation.rotateOuter_outerCycle_length, W.mirror_outerCycle, List.length_reverse], ?_⟩
  intro m hm
  rw [WTriangulation.rotateOuter_outerCycle_getElem]
  simp only [W.mirror_outerCycle, List.length_reverse, List.getElem_reverse]

/-! ### Case 2.1 (`x = 0` and `y = a_path.length - 1`) -/

private lemma case21_tb_no_chord (T_cur W2 T1 : WTriangulation V)
    {a_path b_path c_path d_path : List V}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path 0 (a_path.length - 1))
    (hno_chord : ∀ (k : ℕ) (hk : k < b_path.length), 2 ≤ k →
      ¬ T_cur.G.Adj (d_path[0]'(by have := pre.hd_pos; omega)) (b_path[k]'hk))
    (hW2_outer : W2.outerCycle =
      T_cur.outerArc (pre.idxB 1 (by have := pre.hb_len; omega))
        (pre.idxD 0 le_rfl (by have := pre.hd_pos; omega)))
    (hW2_le : W2.G ≤ T_cur.G)
    (hT1_G : T1.G = W2.G)
    (hT1_len : T1.outerCycle.length = W2.outerCycle.length)
    (hT1_get : ∀ (m : ℕ) (hm : m < T1.outerCycle.length),
      T1.outerCycle[m]'hm =
        W2.outerCycle[(W2.outerCycle.length - 1 + m) % W2.outerCycle.length]'(Nat.mod_lt _ (by have := W2.houter_len; omega))) :
    IsThreeBoundary T1
      ([d_path[0]'(by have := pre.hd_pos; omega)] ++ b_path.tail)
      c_path
      ([a_path[0]'(by have := pre.ha_len; omega)] ++ d_path.reverse) := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len; have hd := pre.hd_pos
  have ho := pre.outer_len
  let iu := pre.idxD 0 le_rfl (by omega)
  let iv := pre.idxB 1 (by omega)
  change W2.outerCycle = T_cur.outerArc iv iu at hW2_outer
  have ho' : T_cur.outerCycle.length = 1 + d_path.length + (b_path.length - 1) + (c_path.length - 1) := by
    omega
  have hd_vu : outerDist iv iu = (b_path.length - 2) + (c_path.length - 1) + 1 + (d_path.length - 1) := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxB]
    have h1 : d_path.length - 0 + T_cur.outerCycle.length -
        (1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + 1) =
        (b_path.length - 2) + (c_path.length - 1) + 1 + (d_path.length - 1) := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hW2_len : W2.outerCycle.length = 1 + (b_path.length - 1) + (c_path.length - 1) + d_path.length - 1 := by
    rw [hW2_outer, T_cur.outerArc_length, hd_vu]; omega
  let a1' := [d_path[0]'(by omega)] ++ b_path.tail
  let b1' := c_path
  let c1' := [a_path[0]'(by omega)] ++ d_path.reverse
  have hT1_outer : T1.outerCycle = a1'.dropLast ++ b1'.dropLast ++ c1'.dropLast := by
    apply List.ext_getElem
    · simp only [hT1_len, hW2_len, List.length_append, List.length_dropLast, List.length_singleton,
        List.length_tail, List.length_reverse, a1', b1', c1']; omega
    · intro m hm1 hm2
      rw [hT1_get m hm1]
      have hm_lt : m < d_path.length + (b_path.length - 1) + (c_path.length - 1) := by omega
      cases m with
      | zero =>
        have hpos : (W2.outerCycle.length - 1 + 0) % W2.outerCycle.length =
            (b_path.length - 2) + (c_path.length - 1) + 1 + (d_path.length - 1) := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hpos, hW2_outer]
        rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iv.val + ((b_path.length - 2) + (c_path.length - 1) + 1 + (d_path.length - 1))) %
            T_cur.outerCycle.length = d_path.length - 0 := by
          have : iv.val + ((b_path.length - 2) + (c_path.length - 1) + 1 + (d_path.length - 1)) =
              d_path.length + T_cur.outerCycle.length := by
            simp only [iv, Prop14Preconds.idxB]; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hmod]
        have h0 := pre.get_idxD 0 le_rfl (by omega)
        simp only [Prop14Preconds.idxD, List.get_eq_getElem] at h0
        rw [h0]
        rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_tail]; omega),
            List.getElem_append_left (by simp only [a1', List.length_dropLast, List.length_append, List.length_singleton, List.length_tail]; omega),
            List.getElem_dropLast]
        simp [a1']
      | succ m1 =>
        have hpos : (W2.outerCycle.length - 1 + (m1 + 1)) % W2.outerCycle.length = m1 := by
          have : W2.outerCycle.length - 1 + (m1 + 1) = m1 + W2.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos, hW2_outer]
        rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        by_cases h1 : m1 < b_path.length - 2
        · have hmod : (iv.val + m1) % T_cur.outerCycle.length =
              1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + (m1 + 1) := by
            simp only [iv, Prop14Preconds.idxB]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp_rw [hmod]
          have hb1 := pre.get_idxB (m1 + 1) (by omega)
          simp only [Prop14Preconds.idxB, List.get_eq_getElem] at hb1; rw [hb1]
          rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_tail]; omega),
              List.getElem_append_left (by simp only [a1', List.length_dropLast, List.length_append, List.length_singleton, List.length_tail]; omega),
              List.getElem_dropLast]
          simp only [a1', List.singleton_append, List.getElem_cons_succ, List.getElem_tail]
        · by_cases h2 : m1 < (b_path.length - 2) + (c_path.length - 1)
          · have hmod : (iv.val + m1) % T_cur.outerCycle.length =
                (1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + (b_path.length - 1) +
                  (m1 - (b_path.length - 2))) % T_cur.outerCycle.length := by
              congr 1; simp only [iv, Prop14Preconds.idxB]; omega
            simp_rw [hmod]
            have hc1 := pre.get_idxC (m1 - (b_path.length - 2)) (by omega)
            simp only [Prop14Preconds.idxC, List.get_eq_getElem] at hc1; rw [hc1]
            rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_tail]; omega),
                List.getElem_append_right (by simp only [a1', List.length_dropLast, List.length_append, List.length_singleton, List.length_tail]; omega),
                List.getElem_dropLast]
            simp only [b1']; congr 1
            simp only [a1', List.length_dropLast, List.length_append, List.length_singleton, List.length_tail]; omega
          · by_cases h3 : m1 = (b_path.length - 2) + (c_path.length - 1)
            · have hmod : (iv.val + m1) % T_cur.outerCycle.length = 0 := by
                have : iv.val + m1 = T_cur.outerCycle.length := by
                  simp only [iv, Prop14Preconds.idxB]; omega
                rw [this, Nat.mod_self]
              simp_rw [hmod]
              have ha0 := pre.get_idxA0
              simp only [Prop14Preconds.idxA0, List.get_eq_getElem] at ha0; rw [ha0]
              rw [List.getElem_append_right (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_tail]; omega),
                  List.getElem_dropLast]
              simp_rw [show m1 + 1 - (a1'.dropLast ++ b1'.dropLast).length = 0 by
                simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton,
                  List.length_tail]; omega]
              simp [c1']
            · have hmod : (iv.val + m1) % T_cur.outerCycle.length =
                  d_path.length - (d_path.length - (m1 - ((b_path.length - 2) + (c_path.length - 1)))) := by
                have : iv.val + m1 = (m1 - ((b_path.length - 2) + (c_path.length - 1))) + T_cur.outerCycle.length := by
                  simp only [iv, Prop14Preconds.idxB]; omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
              simp_rw [hmod]
              have hd1 := pre.get_idxD (d_path.length - (m1 - ((b_path.length - 2) + (c_path.length - 1))))
                (by omega) (by omega)
              simp only [Prop14Preconds.idxD, List.get_eq_getElem] at hd1; rw [hd1]
              rw [List.getElem_append_right (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_tail]; omega),
                  List.getElem_dropLast]
              simp only [c1', List.singleton_append]
              simp_rw [show m1 + 1 - (a1'.dropLast ++ b1'.dropLast).length =
                (m1 - (a1'.dropLast ++ b1'.dropLast).length) + 1 by
                simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton,
                  List.length_tail]; omega]
              rw [List.getElem_cons_succ, List.getElem_reverse]
              congr 1
              simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton,
                List.length_tail]; omega
  exact
    { ha_len := by simp; omega
      hb_len := hc
      hc_len := by simp; omega
      hab_end := by
        simp only [List.singleton_append, List.length_cons, List.length_tail]
        simp_rw [show b_path.length - 1 + 1 - 1 = (b_path.length - 2) + 1 by omega]
        rw [List.getElem_cons_succ, List.getElem_tail]
        have : b_path[b_path.length - 2 + 1]'(by omega) = b_path[b_path.length - 1]'(by omega) := by
          congr 1; omega
        rw [this]; exact pre.hbc_end
      hbc_end := by simpa [c1'] using pre.hca_end
      hca_end := by
        simp only [List.singleton_append, List.length_cons, List.length_reverse]
        simp_rw [show d_path.length + 1 - 1 = (d_path.length - 1) + 1 by omega]
        rw [List.getElem_cons_succ, List.getElem_reverse]
        simp only [List.getElem_cons_zero]
        congr 1; omega
      houter := hT1_outer
      ha_chordless := fun i j hj hab hadj => by
        have hT : T_cur.G.Adj _ _ := hW2_le (hT1_G ▸ hadj)
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j1 =>
            simp only [List.singleton_append, List.getElem_cons_zero, List.getElem_cons_succ,
              List.getElem_tail] at hT
            exact hno_chord (j1 + 1) (by simp at hj; omega) (by omega) hT
        | succ i1 =>
          cases j with
          | zero => omega
          | succ j1 =>
            simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_tail] at hT
            exact pre.hb_chordless (i1 + 1) (j1 + 1) (by simp at hj; omega) (by omega) hT
      hb_chordless := fun i j hj hab hadj => pre.hc_chordless i j hj hab (hW2_le (hT1_G ▸ hadj))
      hc_chordless := fun i j hj hab hadj => by
        have hT : T_cur.G.Adj _ _ := hW2_le (hT1_G ▸ hadj)
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j1 =>
            simp only [List.singleton_append, List.getElem_cons_zero, List.getElem_cons_succ,
              List.getElem_reverse] at hT
            exact pre.hd_no_a1_chord (d_path.length - 1 - j1) (by simp at hj; omega)
              ((T_cur.G.adj_comm _ _).mp hT)
        | succ i1 =>
          cases j with
          | zero => omega
          | succ j1 =>
            simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_reverse] at hT
            exact pre.hd_chordless (d_path.length - 1 - j1) (d_path.length - 1 - i1)
              (by simp at hj; omega) (by simp at hj; omega) ((T_cur.G.adj_comm _ _).mp hT) }

private lemma case21_tb_with_chord (T_cur W2 T1 : WTriangulation V)
    {a_path b_path c_path d_path : List V}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path 0 (a_path.length - 1))
    (k0 : ℕ) (hk0_ge : 2 ≤ k0) (hk0_lt : k0 < b_path.length)
    (hk0_adj : T_cur.G.Adj (d_path[0]'(by have := pre.hd_pos; omega)) (b_path[k0]'hk0_lt))
    (hW2_outer : W2.outerCycle =
      T_cur.outerArc (pre.idxB 1 (by have := pre.hb_len; omega))
        (pre.idxD 0 le_rfl (by have := pre.hd_pos; omega)))
    (hW2_le : W2.G ≤ T_cur.G)
    (hT1_G : T1.G = W2.G)
    (hT1_len : T1.outerCycle.length = W2.outerCycle.length)
    (hT1_get : ∀ (m : ℕ) (hm : m < T1.outerCycle.length),
      T1.outerCycle[m]'hm =
        W2.outerCycle[W2.outerCycle.length - 1 - ((W2.outerCycle.length - 1 + m) % W2.outerCycle.length)]'(by
          have hlt := Nat.mod_lt (W2.outerCycle.length - 1 + m)
            (by have := W2.houter_len; omega : 0 < W2.outerCycle.length)
          omega)) :
    IsThreeBoundary T1
      ([b_path[1]'(by have := pre.hb_len; omega)] ++ d_path ++ [a_path[0]'(by have := pre.ha_len; omega)])
      c_path.reverse
      b_path.tail.reverse := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len; have hd := pre.hd_pos
  have ho := pre.outer_len
  let iu := pre.idxD 0 le_rfl (by omega)
  let iv := pre.idxB 1 (by omega)
  change W2.outerCycle = T_cur.outerArc iv iu at hW2_outer
  have ho' : T_cur.outerCycle.length = 1 + d_path.length + (b_path.length - 1) + (c_path.length - 1) := by
    omega
  have hd_vu : outerDist iv iu = (b_path.length - 2) + (c_path.length - 1) + 1 + (d_path.length - 1) := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxB]
    have h1 : d_path.length - 0 + T_cur.outerCycle.length -
        (1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + 1) =
        (b_path.length - 2) + (c_path.length - 1) + 1 + (d_path.length - 1) := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hW2_len : W2.outerCycle.length = (b_path.length - 2) + (c_path.length - 1) + 1 + d_path.length := by
    rw [hW2_outer, T_cur.outerArc_length, hd_vu]; omega
  -- 4-line chordlessness proof: `splitAlongChord (idxD 0) (idxB k0)` separates `b_1` from `d_1..d_{s-1}, a_0`!
  have hb1_sep : ∀ (w : V), (w = a_path[0]'(by omega) ∨ ∃ (m : ℕ) (hm : m < d_path.length), 1 ≤ m ∧ w = d_path[m]'hm) →
      ¬ T_cur.G.Adj (b_path[1]'(by omega)) w := by
    let ik := pre.idxB k0 hk0_lt
    have hne_uk : iu ≠ ik := fun h => by
      have := congrArg Fin.val h; simp [iu, ik, Prop14Preconds.idxD, Prop14Preconds.idxB] at this; omega
    have hnot_adj_uk : cycNext T_cur.houter_len iu ≠ ik ∧ cycNext T_cur.houter_len ik ≠ iu := by
      constructor <;> intro h <;> have hval := congrArg Fin.val h <;>
        simp only [cycNext, iu, ik, Prop14Preconds.idxD, Prop14Preconds.idxB] at hval
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · by_cases hlt : 1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + k0 + 1 < T_cur.outerCycle.length
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have : 1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + k0 + 1 =
              T_cur.outerCycle.length := by omega
          rw [this, Nat.mod_self] at hval; omega
    have hadj_uk : T_cur.G.Adj (T_cur.outerCycle.get iu) (T_cur.outerCycle.get ik) := by
      rw [pre.get_idxD, pre.get_idxB]; exact hk0_adj
    obtain ⟨Wa, Wb, hWa_out, hWb_out, _, _, hsup_ab, _, _, hinter_ab, _, _, _, _⟩ :=
      T_cur.splitAlongChord iu ik hne_uk hadj_uk hnot_adj_uk.1 hnot_adj_uk.2
    rw [pre.get_idxD, pre.get_idxB] at hinter_ab
    have hinter_ab' : Wa.verts ∩ Wb.verts = {d_path[0]'(by omega), b_path[k0]'hk0_lt} := by simpa using hinter_ab
    have hd_uk : outerDist iu ik = k0 + 1 := by
      unfold outerDist; simp only [iu, ik, Prop14Preconds.idxD, Prop14Preconds.idxB]
      have h1 : 1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + k0 +
          T_cur.outerCycle.length - (d_path.length - 0) = (k0 + 1) + T_cur.outerCycle.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hd_ku : outerDist ik iu = T_cur.outerCycle.length - (k0 + 1) := by
      have := outerDist_add_symm hne_uk; omega
    have hb1_Wa : b_path[1]'(by omega) ∈ Wa.verts := by
      apply Wa.outerCycle_subset_verts
      rw [hWa_out, List.mem_toFinset]
      refine List.mem_iff_getElem.mpr ⟨2, by rw [T_cur.outerArc_length, hd_uk]; omega, ?_⟩
      rw [T_cur.outerArc_getElem, List.get_eq_getElem]
      have hmod : (iu.val + 2) % T_cur.outerCycle.length = (pre.idxB 1 (by omega)).val := by
        simp only [iu, Prop14Preconds.idxD, Prop14Preconds.idxB]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp_rw [hmod]; exact pre.get_idxB 1 (by omega)
    have hb1_not_Wb : b_path[1]'(by omega) ∉ Wb.verts := fun hb1_Wb => by
      have hmem : b_path[1]'(by omega) ∈ ({d_path[0]'(by omega), b_path[k0]'hk0_lt} : Finset V) :=
        hinter_ab' ▸ Finset.mem_inter.mpr ⟨hb1_Wa, hb1_Wb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
          ((pre.get_idxB 1 (by omega)).trans (h.trans (pre.get_idxD 0 le_rfl (by omega)).symm)))
        simp only [Prop14Preconds.idxB, Prop14Preconds.idxD] at hfin; omega
      · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
          ((pre.get_idxB 1 (by omega)).trans (h.trans (pre.get_idxB k0 hk0_lt).symm)))
        simp only [Prop14Preconds.idxB] at hfin; omega
    intro w hw hadj_b1w
    have hw_Wb : w ∈ Wb.verts := by
      apply Wb.outerCycle_subset_verts
      rw [hWb_out, List.mem_toFinset]
      rcases hw with rfl | ⟨m, hm, hm1, rfl⟩
      · refine List.mem_iff_getElem.mpr ⟨(b_path.length - 1 - k0) + (c_path.length - 1),
          by rw [T_cur.outerArc_length, hd_ku]; omega, ?_⟩
        rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (ik.val + ((b_path.length - 1 - k0) + (c_path.length - 1))) % T_cur.outerCycle.length = 0 := by
          have : ik.val + ((b_path.length - 1 - k0) + (c_path.length - 1)) = T_cur.outerCycle.length := by
            simp only [ik, Prop14Preconds.idxB]; omega
          rw [this, Nat.mod_self]
        simp_rw [hmod]; exact pre.get_idxA0
      · refine List.mem_iff_getElem.mpr ⟨(b_path.length - 1 - k0) + (c_path.length - 1) + (d_path.length - m),
          by rw [T_cur.outerArc_length, hd_ku]; omega, ?_⟩
        rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (ik.val + ((b_path.length - 1 - k0) + (c_path.length - 1) + (d_path.length - m))) %
            T_cur.outerCycle.length = d_path.length - m := by
          have : ik.val + ((b_path.length - 1 - k0) + (c_path.length - 1) + (d_path.length - m)) =
              (d_path.length - m) + T_cur.outerCycle.length := by
            simp only [ik, Prop14Preconds.idxB]; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hmod]; exact pre.get_idxD m (by omega) hm
    have hw_not_Wa : w ∉ Wa.verts := fun hw_Wa => by
      have hmem : w ∈ ({d_path[0]'(by omega), b_path[k0]'hk0_lt} : Finset V) :=
        hinter_ab' ▸ Finset.mem_inter.mpr ⟨hw_Wa, hw_Wb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hw with rfl | ⟨m, hm, hm1, rfl⟩
      · rcases hmem with h | h
        · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
            (pre.get_idxA0.trans (h.trans (pre.get_idxD 0 le_rfl (by omega)).symm)))
          simp only [Prop14Preconds.idxA0, Prop14Preconds.idxD] at hfin; omega
        · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
            (pre.get_idxA0.trans (h.trans (pre.get_idxB k0 hk0_lt).symm)))
          simp only [Prop14Preconds.idxA0, Prop14Preconds.idxB] at hfin; omega
      · rcases hmem with h | h
        · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
            ((pre.get_idxD m (by omega) hm).trans (h.trans (pre.get_idxD 0 le_rfl (by omega)).symm)))
          simp only [Prop14Preconds.idxD] at hfin; omega
        · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
            ((pre.get_idxD m (by omega) hm).trans (h.trans (pre.get_idxB k0 hk0_lt).symm)))
          simp only [Prop14Preconds.idxD, Prop14Preconds.idxB] at hfin; omega
    have hsup_adj : (Wa.G ⊔ Wb.G).Adj (b_path[1]'(by omega)) w := hsup_ab.symm ▸ hadj_b1w
    rcases hsup_adj with ha_e | hb_e
    · exact hw_not_Wa (Wa.hsupp ha_e).2
    · exact hb1_not_Wb (Wb.hsupp hb_e).1
  let a1' := [b_path[1]'(by omega)] ++ d_path ++ [a_path[0]'(by omega)]
  let b1' := c_path.reverse
  let c1' := b_path.tail.reverse
  have hT1_outer : T1.outerCycle = a1'.dropLast ++ b1'.dropLast ++ c1'.dropLast := by
    apply List.ext_getElem
    · simp only [hT1_len, hW2_len, List.length_append, List.length_dropLast, List.length_singleton,
        List.length_tail, List.length_reverse, a1', b1', c1']; omega
    · intro m hm1 hm2
      rw [hT1_get m hm1]
      have hm_lt : m < (b_path.length - 2) + (c_path.length - 1) + 1 + d_path.length := by omega
      cases m with
      | zero =>
        have hpos : (W2.outerCycle.length - 1 + 0) % W2.outerCycle.length = W2.outerCycle.length - 1 := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos, show W2.outerCycle.length - 1 - (W2.outerCycle.length - 1) = 0 by omega, hW2_outer]
        rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iv.val + 0) % T_cur.outerCycle.length = iv.val := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt iv.isLt]
        simp_rw [hmod]
        have hb1 := pre.get_idxB 1 (by omega)
        simp only [List.get_eq_getElem] at hb1; rw [hb1]
        rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_reverse]; omega),
            List.getElem_append_left (by simp only [a1', List.length_dropLast, List.length_append, List.length_singleton]; omega),
            List.getElem_dropLast]
        simp [a1']
      | succ m1 =>
        have hpos : (W2.outerCycle.length - 1 + (m1 + 1)) % W2.outerCycle.length = m1 := by
          have : W2.outerCycle.length - 1 + (m1 + 1) = m1 + W2.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp_rw [hpos, hW2_len, hW2_outer]
        rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        by_cases h1 : m1 < d_path.length
        · have hmod : (iv.val + ((b_path.length - 2) + (c_path.length - 1) + 1 + d_path.length - 1 - m1)) %
              T_cur.outerCycle.length = d_path.length - m1 := by
            have : iv.val + ((b_path.length - 2) + (c_path.length - 1) + 1 + d_path.length - 1 - m1) =
                (d_path.length - m1) + T_cur.outerCycle.length := by
              simp only [iv, Prop14Preconds.idxB]; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp_rw [hmod]
          have hd1 := pre.get_idxD m1 (by omega) h1
          simp only [Prop14Preconds.idxD, List.get_eq_getElem] at hd1; rw [hd1]
          rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_reverse]; omega),
              List.getElem_append_left (by simp only [a1', List.length_dropLast, List.length_append, List.length_singleton]; omega),
              List.getElem_dropLast]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega)]
          simp only [List.singleton_append, List.getElem_cons_succ]
        · by_cases h2 : m1 = d_path.length
          · have hmod : (iv.val + ((b_path.length - 2) + (c_path.length - 1) + 1 + d_path.length - 1 - m1)) %
                T_cur.outerCycle.length = 0 := by
              have : iv.val + ((b_path.length - 2) + (c_path.length - 1) + 1 + d_path.length - 1 - m1) =
                  T_cur.outerCycle.length := by
                simp only [iv, Prop14Preconds.idxB]; omega
              rw [this, Nat.mod_self]
            simp_rw [hmod]
            have ha0 := pre.get_idxA0
            simp only [Prop14Preconds.idxA0, List.get_eq_getElem] at ha0; rw [ha0]
            rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_reverse]; omega),
                List.getElem_append_right (by simp only [a1', List.length_dropLast, List.length_append, List.length_singleton]; omega),
                List.getElem_dropLast]
            simp only [b1', List.getElem_reverse]
            simp_rw [show c_path.length - 1 - (m1 + 1 - a1'.dropLast.length) = c_path.length - 1 by
              simp only [a1', List.length_dropLast, List.length_append, List.length_singleton]; omega]
            exact pre.hca_end.symm
          · by_cases h3 : m1 < d_path.length + (c_path.length - 1)
            · have hmod : (iv.val + ((b_path.length - 2) + (c_path.length - 1) + 1 + d_path.length - 1 - m1)) %
                  T_cur.outerCycle.length =
                  (1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + (b_path.length - 1) +
                    (d_path.length + (c_path.length - 1) - m1)) % T_cur.outerCycle.length := by
                congr 1; simp only [iv, Prop14Preconds.idxB]; omega
              simp_rw [hmod]
              have hc1 := pre.get_idxC (d_path.length + (c_path.length - 1) - m1) (by omega)
              simp only [Prop14Preconds.idxC, List.get_eq_getElem] at hc1; rw [hc1]
              rw [List.getElem_append_left (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_reverse]; omega),
                  List.getElem_append_right (by simp only [a1', List.length_dropLast, List.length_append, List.length_singleton]; omega),
                  List.getElem_dropLast]
              simp only [b1', List.getElem_reverse]
              congr 1
              simp only [a1', List.length_dropLast, List.length_append, List.length_singleton]; omega
            · have hmod : (iv.val + ((b_path.length - 2) + (c_path.length - 1) + 1 + d_path.length - 1 - m1)) %
                  T_cur.outerCycle.length =
                  1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) +
                    ((b_path.length - 1) - (m1 - (d_path.length + (c_path.length - 1)))) := by
                simp only [iv, Prop14Preconds.idxB]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp_rw [hmod]
              have hb1 := pre.get_idxB ((b_path.length - 1) - (m1 - (d_path.length + (c_path.length - 1)))) (by omega)
              simp only [Prop14Preconds.idxB, List.get_eq_getElem] at hb1; rw [hb1]
              rw [List.getElem_append_right (by simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton, List.length_reverse]; omega),
                  List.getElem_dropLast]
              simp only [c1', List.getElem_reverse, List.getElem_tail]
              congr 1
              simp only [a1', b1', List.length_append, List.length_dropLast, List.length_singleton,
                List.length_reverse, List.length_tail]; omega
  exact
    { ha_len := by simp
      hb_len := by simp; omega
      hc_len := by simp; omega
      hab_end := by
        simp only [List.length_append, List.length_singleton, List.getElem_reverse, Nat.sub_zero]
        rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
        simp_rw [show 1 + d_path.length + 1 - 1 - ([b_path[1]'(by omega)] ++ d_path).length = 0 by
          simp only [List.length_append, List.length_singleton]; omega]
        exact pre.hca_end.symm
      hbc_end := by
        simp only [List.length_reverse, List.getElem_reverse, List.length_tail, List.getElem_tail]
        simp_rw [show c_path.length - 1 - (c_path.length - 1) = 0 by omega,
          show b_path.length - 1 - 1 - 0 + 1 = b_path.length - 1 by omega]
        exact pre.hbc_end.symm
      hca_end := by
        simp only [List.length_reverse, List.getElem_reverse, List.length_tail, List.getElem_tail]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega)]
        simp only [List.singleton_append, List.getElem_cons_zero]
        congr 1; omega
      houter := hT1_outer
      ha_chordless := fun i j hj hab hadj => by
        have hT : T_cur.G.Adj _ _ := hW2_le (hT1_G ▸ hadj)
        have hlen : ([b_path[1]'(by omega)] ++ d_path ++ [a_path[0]'(by omega)]).length = d_path.length + 2 := by
          simp
        cases i with
        | zero =>
          simp only [List.singleton_append] at hT
          rw [List.getElem_append_left (by simp)] at hT
          simp only [List.getElem_cons_zero] at hT
          by_cases hj_last : j = d_path.length + 1
          · rw [List.getElem_append_right (by simp; omega)] at hT
            simp_rw [show j - (b_path[1]'(by omega) :: d_path).length = 0 by simp only [List.length_cons]; omega] at hT
            exact hb1_sep (a_path[0]'(by omega)) (Or.inl rfl) hT
          · rw [List.getElem_append_left (by simp; omega)] at hT
            cases j with
            | zero => omega
            | succ j1 =>
              simp only [List.getElem_cons_succ] at hT
              exact hb1_sep (d_path[j1]'(by omega)) (Or.inr ⟨j1, by omega, by omega, rfl⟩) hT
        | succ i1 =>
          simp only [List.singleton_append] at hT
          rw [List.getElem_append_left (by simp; omega)] at hT
          simp only [List.getElem_cons_succ] at hT
          by_cases hj_last : j = d_path.length + 1
          · rw [List.getElem_append_right (by simp; omega)] at hT
            simp_rw [show j - (b_path[1]'(by omega) :: d_path).length = 0 by simp only [List.length_cons]; omega] at hT
            exact pre.hd_no_a1_chord i1 (by omega) hT
          · rw [List.getElem_append_left (by simp; omega)] at hT
            cases j with
            | zero => omega
            | succ j1 =>
              simp only [List.getElem_cons_succ] at hT
              exact pre.hd_chordless i1 j1 (by omega) (by omega) hT
      hb_chordless := fun i j hj hab hadj => by
        have hT : T_cur.G.Adj _ _ := hW2_le (hT1_G ▸ hadj)
        simp only [List.getElem_reverse] at hT
        exact pre.hc_chordless (c_path.length - 1 - j) (c_path.length - 1 - i)
          (by simp at hj; omega) (by simp at hj; omega) ((T_cur.G.adj_comm _ _).mp hT)
      hc_chordless := fun i j hj hab hadj => by
        have hT : T_cur.G.Adj _ _ := hW2_le (hT1_G ▸ hadj)
        simp only [List.getElem_reverse, List.getElem_tail, List.length_tail] at hT
        exact pre.hb_chordless (b_path.length - 1 - 1 - j + 1) (b_path.length - 1 - 1 - i + 1)
          (by simp at hj; omega) (by simp at hj; omega) ((T_cur.G.adj_comm _ _).mp hT) }

/-- **Case 2.1 of Property 14**: `x = 0` and `y = a_path.length - 1` (`d_x a_y = d_1 a_p`). -/
theorem prop14_case_21 (T_cur : WTriangulation V) {a_path b_path c_path d_path : List V}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path 0 (a_path.length - 1))
    (ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
      (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < T_cur.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B) :
    ∃ A B : SimpleGraph (StellVert V),
      Property14Inv T_cur a_path b_path c_path d_path 0 (a_path.length - 1) pre A B := by
  classical
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len; have hd := pre.hd_pos
  have ho := pre.outer_len
  let d0 := d_path[0]'(by omega)
  let b0 := b_path[0]'(by omega)
  let b1 := b_path[1]'(by omega)
  let iu := pre.idxD 0 le_rfl (by omega)
  let iv := pre.idxB 1 (by omega)
  have hiu_get : T_cur.outerCycle.get iu = d0 := pre.get_idxD 0 le_rfl (by omega)
  have hiv_get : T_cur.outerCycle.get iv = b1 := pre.get_idxB 1 (by omega)
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxB] at this; omega
  have hnot_adj : cycNext T_cur.houter_len iu ≠ iv ∧ cycNext T_cur.houter_len iv ≠ iu := by
    constructor <;> intro h <;> have hval := congrArg Fin.val h <;>
      simp only [cycNext, iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxB] at hval
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · by_cases hlt : 1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + 1 + 1 < T_cur.outerCycle.length
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have : 1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + 1 + 1 =
            T_cur.outerCycle.length := by omega
        rw [this, Nat.mod_self] at hval; omega
  have hadj_uv : T_cur.G.Adj (T_cur.outerCycle.get iu) (T_cur.outerCycle.get iv) := by
    rw [hiu_get, hiv_get]; exact pre.hd0_b2
  obtain ⟨W1, W2, hW1_outer, hW2_outer, _, hW2_le, hsup, _, hverts_union, hverts_inter,
    hfaces_disj, hfaces_union, _, hW2_lt⟩ :=
    T_cur.splitAlongChord iu iv hne hadj_uv hnot_adj.1 hnot_adj.2
  rw [hiu_get, hiv_get] at hverts_inter
  have hverts_inter' : W1.verts ∩ W2.verts = {d0, b1} := by simpa using hverts_inter
  have hd_uv : outerDist iu iv = 2 := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxB]
    have h1 : 1 + (d_path.length - 0) + (a_path.length - 1 - (a_path.length - 1)) + 1 +
        T_cur.outerCycle.length - (d_path.length - 0) = 2 + T_cur.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hW1_tri : W1.outerCycle = [d0, b0, b1] := by
    rw [hW1_outer]
    apply List.ext_getElem
    · simp [T_cur.outerArc_length, hd_uv]
    · intro m hm1 _
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by simp [T_cur.outerArc_length, hd_uv] at hm1; omega
      rcases hm_cases with rfl | rfl | rfl
      · rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iu.val + 0) % T_cur.outerCycle.length = iu.val := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt iu.isLt]
        simp_rw [hmod]; exact hiu_get
      · rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iu.val + 1) % T_cur.outerCycle.length = (pre.idxB 0 (by omega)).val := by
          simp only [iu, Prop14Preconds.idxD, Prop14Preconds.idxB]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hmod]; exact pre.get_idxB 0 (by omega)
      · rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iu.val + 2) % T_cur.outerCycle.length = iv.val := by
          simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxB]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hmod]; exact hiv_get
  have hd0_ne_b0 : d0 ≠ b0 := T_cur.G.ne_of_adj pre.hd0_b1
  have hb0_ne_b1 : b0 ≠ b1 := fun h => by
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
      ((pre.get_idxB 0 (by omega)).trans (h.trans (pre.get_idxB 1 (by omega)).symm)))
    simp only [Prop14Preconds.idxB] at hfin; omega
  have hb1_ne_d0 : b1 ≠ d0 := (T_cur.G.ne_of_adj pre.hd0_b2).symm
  have hb0_not_W2 : b0 ∉ W2.verts := fun hb0_W2 => by
    have hb0_W1 : b0 ∈ W1.verts := W1.outerCycle_subset_verts (by rw [hW1_tri]; simp)
    have hmem : b0 ∈ ({d0, b1} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨hb0_W1, hb0_W2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hd0_ne_b0 h.symm
    · exact hb0_ne_b1 h
  obtain ⟨f, hf_T, hf_eq0⟩ := pre.hd0_face
  have hf_eq : f.1 = {d0, b0, b1} := by
    rw [hf_eq0]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp [d0, b0, b1],
           by rintro (rfl | rfl | rfl) <;> simp [d0, b0, b1]⟩
  have hf_W1 : f ∈ W1.innerFaces := by
    rw [← hfaces_union, Finset.mem_union] at hf_T
    rcases hf_T with h1 | h2
    · exact h1
    · exact (hb0_not_W2 (W2.innerFace_subset_verts h2 (by rw [hf_eq]; simp))).elim
  obtain ⟨_, hW1_verts, hW1_faces, hW1_G⟩ := W1.K3_of_innerFace_eq_outer hW1_tri hf_W1 hf_eq
  -- Unified summary bundle from `ih13` on `W2` in both branches (`¬ has_d1_bi` and `has_d1_bi`)!
  let S2 : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  obtain ⟨A1, B1, hext1, hA1_cog, hB1_cog, hA1_conn, hB1_2comp, hA1_side, hB1_a1ds, hB1_d_br, hB1_b_br, hA1_c_br⟩ :
      ∃ A1 B1 : SimpleGraph (StellVert V),
        ExtendableStellation W2.G W2.verts W2.innerFaces A1 B1 ∧
        IsCOG A1 ∧ IsCOG B1 ∧
        ConnectedOn A1 S2 ∧
        HasTwoCompsSep B1 S2 (origVert d0) (origVert b1) ∧
        IsSide A1 (origVert d0) (origVert b1) ∧
        IsCOGBridge B1 (origVert (a_path[0]'(by omega))) (origVert (d_path[d_path.length - 1]'(by omega))) ∧
        (∀ (i : ℕ) (hi : i + 1 < d_path.length), IsCOGBridge B1 (origVert (d_path[i]'(by omega))) (origVert (d_path[i + 1]'hi))) ∧
        (∀ (j : ℕ) (hj : j + 1 < b_path.length), 1 ≤ j → IsCOGBridge B1 (origVert (b_path[j]'(by omega))) (origVert (b_path[j + 1]'hj))) ∧
        (∀ (k : ℕ) (hk : k + 1 < c_path.length), IsCOGBridge A1 (origVert (c_path[k]'(by omega))) (origVert (c_path[k + 1]'hk))) := by
    by_cases hchord : ∃ (k : ℕ) (hk : k < b_path.length), 2 ≤ k ∧ T_cur.G.Adj d0 (b_path[k]'hk)
    · obtain ⟨k0, hk0_lt, hk0_ge, hk0_adj⟩ := hchord
      obtain ⟨T1, hT1_V, hT1_G, hT1_F, hT1_num, hT1_len, hT1_get⟩ :=
        exists_mirror_rotateOuter21 W2 (W2.outerCycle.length - 1)
      let a1' := [b1] ++ d_path ++ [a_path[0]'(by omega)]
      let b1' := c_path.reverse
      let c1' := b_path.tail.reverse
      have tb1 : IsThreeBoundary T1 a1' b1' c1' :=
        case21_tb_with_chord T_cur W2 T1 pre k0 hk0_ge hk0_lt hk0_adj hW2_outer hW2_le hT1_G hT1_len hT1_get
      obtain ⟨A1, B1, h1⟩ := ih13 T1 a1' b1' c1' tb1 (hT1_num.symm ▸ hW2_lt)
      have hext1 : ExtendableStellation W2.G W2.verts W2.innerFaces A1 B1 := by
        rw [← hT1_G, ← hT1_V, ← hT1_F]; exact h1.hext
      have hA1_conn : ConnectedOn A1 S2 := by have h0 := h1.hA_conn; rw [hT1_V, hT1_F] at h0; exact h0
      have hB1_2c0 : HasTwoCompsSep B1 S2 (origVert (a_path[0]'(by omega))) (origVert (c_path[0]'(by omega))) := by
        have h0 := h1.hB_2comp; rw [hT1_V, hT1_F] at h0
        have hb0' : b1'[0]'(by simp [b1']; omega) = a_path[0]'(by omega) := by
          simp [b1', pre.hca_end]
        have hbl' : b1'[b1'.length - 1]'(by simp [b1']; omega) = c_path[0]'(by omega) := by
          simp only [b1', List.length_reverse, List.getElem_reverse]
          simp_rw [show c_path.length - 1 - (c_path.length - 1) = 0 by omega]
        rwa [hb0', hbl'] at h0
      have hB1_d_br : ∀ (i : ℕ) (hi : i + 1 < d_path.length),
          IsCOGBridge B1 (origVert (d_path[i]'(by omega))) (origVert (d_path[i + 1]'hi)) := fun i hi => by
        have hbr := h1.ha_bridges (i + 1) (by simp [a1']; omega) (by omega)
        simp only [a1', List.singleton_append] at hbr
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)] at hbr
        simpa only [List.getElem_cons_succ] using hbr
      have hB1_a1ds : IsCOGBridge B1 (origVert (a_path[0]'(by omega))) (origVert (d_path[d_path.length - 1]'(by omega))) := by
        have hbr := h1.ha_bridges ((d_path.length - 1) + 1) (by simp [a1']; omega) (by omega)
        simp only [a1', List.singleton_append] at hbr
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)] at hbr
        simp only [List.getElem_cons_succ, List.length_cons] at hbr
        simp_rw [show d_path.length - 1 + 1 + 1 - (d_path.length + 1) = 0 by omega] at hbr
        simpa only [List.getElem_singleton] using hbr.symm
      have hB1_b_br : ∀ (j : ℕ) (hj : j + 1 < b_path.length), 1 ≤ j →
          IsCOGBridge B1 (origVert (b_path[j]'(by omega))) (origVert (b_path[j + 1]'hj)) := fun j hj hj1 => by
        have hbr := h1.hc_bridges (b_path.length - 2 - j) (by simp [c1']; omega)
        simp only [c1', List.length_tail, List.getElem_reverse, List.getElem_tail] at hbr
        simp_rw [show b_path.length - 1 - 1 - (b_path.length - 2 - j) + 1 = j + 1 by omega,
          show b_path.length - 1 - 1 - (b_path.length - 2 - j + 1) + 1 = j by omega] at hbr
        exact hbr.symm
      have hA1_c_br : ∀ (k : ℕ) (hk : k + 1 < c_path.length),
          IsCOGBridge A1 (origVert (c_path[k]'(by omega))) (origVert (c_path[k + 1]'hk)) := fun k hk => by
        have hbr := h1.hb_bridges (c_path.length - 2 - k) (by simp [b1']; omega)
        simp only [b1', List.getElem_reverse] at hbr
        simp_rw [show c_path.length - 1 - (c_path.length - 2 - k) = k + 1 by omega,
          show c_path.length - 1 - (c_path.length - 2 - k + 1) = k by omega] at hbr
        exact hbr.symm
      have hr_a0_d0 : B1.Reachable (origVert (a_path[0]'(by omega))) (origVert d0) := by
        have h1' := path_reachable (P := (d_path ++ [a_path[0]'(by omega)]).map origVert) (G := B1)
          (fun k hk => by
            simp only [List.length_map, List.length_append, List.length_singleton] at hk
            simp only [List.getElem_map]
            by_cases hk1 : k + 1 < d_path.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
              exact (hB1_d_br k hk1).1
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simp_rw [show k = d_path.length - 1 by omega, show d_path.length - 1 + 1 - d_path.length = 0 by omega]
              exact hB1_a1ds.1.symm)
          (i := 0) (j := d_path.length) (by simp) (by simp)
        simp only [List.getElem_map] at h1'
        rw [List.getElem_append_left (by omega), List.getElem_append_right le_rfl] at h1'
        simpa [d0] using h1'.symm
      have hr_c0_b1 : B1.Reachable (origVert (c_path[0]'(by omega))) (origVert b1) := by
        have h1' := path_reachable (P := b_path.tail.map origVert) (G := B1)
          (fun k hk => by
            simp only [List.length_map, List.length_tail] at hk
            simp only [List.getElem_map, List.getElem_tail]
            exact (hB1_b_br (k + 1) (by omega) (by omega)).1)
          (i := 0) (j := b_path.length - 2) (by simp; omega) (by simp; omega)
        simp only [List.getElem_map, List.getElem_tail] at h1'
        simp_rw [show b_path.length - 2 + 1 = b_path.length - 1 by omega, pre.hbc_end] at h1'
        exact h1'.symm
      have hA1_side : IsSide A1 (origVert d0) (origVert b1) := by
        have hs := h1.ha12_side
        simp only [a1', List.singleton_append] at hs
        rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp; omega)] at hs
        simpa only [List.getElem_cons_zero, List.getElem_cons_succ, d0, b1] using hs.symm
      have hd0_S2 : origVert d0 ∈ S2 := (hext1.hsuppA hA1_side.1).1
      have hb1_S2 : origVert b1 ∈ S2 := (hext1.hsuppA hA1_side.1).2
      have hB1_2comp : HasTwoCompsSep B1 S2 (origVert d0) (origVert b1) :=
        (hB1_2c0.replace_left hd0_S2 hr_a0_d0).replace_right hb1_S2 hr_c0_b1
      exact ⟨A1, B1, hext1, h1.hA_cog, h1.hB_cog, hA1_conn, hB1_2comp, hA1_side, hB1_a1ds, hB1_d_br, hB1_b_br, hA1_c_br⟩
    · push Not at hchord
      obtain ⟨T1, hT1_V, hT1_G, hT1_F, hT1_num, hT1_len, hT1_get⟩ :=
        exists_rotateOuter21 W2 (W2.outerCycle.length - 1)
      let a1' := [d0] ++ b_path.tail
      let b1' := c_path
      let c1' := [a_path[0]'(by omega)] ++ d_path.reverse
      have tb1 : IsThreeBoundary T1 a1' b1' c1' :=
        case21_tb_no_chord T_cur W2 T1 pre hchord hW2_outer hW2_le hT1_G hT1_len hT1_get
      obtain ⟨A1, B1, h1⟩ := ih13 T1 a1' b1' c1' tb1 (hT1_num.symm ▸ hW2_lt)
      have hext1 : ExtendableStellation W2.G W2.verts W2.innerFaces A1 B1 := by
        rw [← hT1_G, ← hT1_V, ← hT1_F]; exact h1.hext
      have hA1_conn : ConnectedOn A1 S2 := by have h0 := h1.hA_conn; rw [hT1_V, hT1_F] at h0; exact h0
      have hB1_2c0 : HasTwoCompsSep B1 S2 (origVert (c_path[0]'(by omega))) (origVert (a_path[0]'(by omega))) := by
        have h0 := h1.hB_2comp; rw [hT1_V, hT1_F] at h0
        simpa [b1', pre.hca_end] using h0
      have hB1_d_br : ∀ (i : ℕ) (hi : i + 1 < d_path.length),
          IsCOGBridge B1 (origVert (d_path[i]'(by omega))) (origVert (d_path[i + 1]'hi)) := fun i hi => by
        have hbr := h1.hc_bridges ((d_path.length - 2 - i) + 1) (by simp [c1']; omega)
        simp only [c1', List.singleton_append, List.getElem_cons_succ, List.getElem_reverse] at hbr
        simp_rw [show d_path.length - 1 - (d_path.length - 2 - i) = i + 1 by omega,
          show d_path.length - 1 - (d_path.length - 2 - i + 1) = i by omega] at hbr
        exact hbr.symm
      have hB1_a1ds : IsCOGBridge B1 (origVert (a_path[0]'(by omega))) (origVert (d_path[d_path.length - 1]'(by omega))) := by
        have hbr := h1.hc_bridges 0 (by simp [c1']; omega)
        simpa [c1', List.singleton_append] using hbr
      have hB1_b_br : ∀ (j : ℕ) (hj : j + 1 < b_path.length), 1 ≤ j →
          IsCOGBridge B1 (origVert (b_path[j]'(by omega))) (origVert (b_path[j + 1]'hj)) := fun j hj hj1 => by
        have hbr := h1.ha_bridges j (by simp [a1']; omega) hj1
        cases j with
        | zero => omega
        | succ j1 =>
          simpa only [a1', List.singleton_append, List.getElem_cons_succ, List.getElem_tail] using hbr
      have hA1_c_br : ∀ (k : ℕ) (hk : k + 1 < c_path.length),
          IsCOGBridge A1 (origVert (c_path[k]'(by omega))) (origVert (c_path[k + 1]'hk)) := h1.hb_bridges
      have hr_a0_d0 : B1.Reachable (origVert (a_path[0]'(by omega))) (origVert d0) := by
        have h1' := path_reachable (P := (d_path ++ [a_path[0]'(by omega)]).map origVert) (G := B1)
          (fun k hk => by
            simp only [List.length_map, List.length_append, List.length_singleton] at hk
            simp only [List.getElem_map]
            by_cases hk1 : k + 1 < d_path.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
              exact (hB1_d_br k hk1).1
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simp_rw [show k = d_path.length - 1 by omega, show d_path.length - 1 + 1 - d_path.length = 0 by omega]
              exact hB1_a1ds.1.symm)
          (i := 0) (j := d_path.length) (by simp) (by simp)
        simp only [List.getElem_map] at h1'
        rw [List.getElem_append_left (by omega), List.getElem_append_right le_rfl] at h1'
        simpa [d0] using h1'.symm
      have hr_c0_b1 : B1.Reachable (origVert (c_path[0]'(by omega))) (origVert b1) := by
        have h1' := path_reachable (P := b_path.tail.map origVert) (G := B1)
          (fun k hk => by
            simp only [List.length_map, List.length_tail] at hk
            simp only [List.getElem_map, List.getElem_tail]
            exact (hB1_b_br (k + 1) (by omega) (by omega)).1)
          (i := 0) (j := b_path.length - 2) (by simp; omega) (by simp; omega)
        simp only [List.getElem_map, List.getElem_tail] at h1'
        simp_rw [show b_path.length - 2 + 1 = b_path.length - 1 by omega, pre.hbc_end] at h1'
        exact h1'.symm
      have hA1_side : IsSide A1 (origVert d0) (origVert b1) := by
        simpa [a1', List.singleton_append, d0, b1] using h1.ha12_side
      have hd0_S2 : origVert d0 ∈ S2 := (hext1.hsuppA hA1_side.1).1
      have hb1_S2 : origVert b1 ∈ S2 := (hext1.hsuppA hA1_side.1).2
      have hB1_2comp : HasTwoCompsSep B1 S2 (origVert d0) (origVert b1) := by
        have hsw := (hB1_2c0.replace_left hb1_S2 hr_c0_b1).replace_right hd0_S2 hr_a0_d0
        exact ⟨hsw.2.1, hsw.1, fun h => hsw.2.2.1 h.symm, fun z hz => (hsw.2.2.2 z hz).symm⟩
      exact ⟨A1, B1, hext1, h1.hA_cog, h1.hB_cog, hA1_conn, hB1_2comp, hA1_side, hB1_a1ds, hB1_d_br, hB1_b_br, hA1_c_br⟩
  -- Glue triangle `W1 = (d0, b0, b1)` to `W2`, swapping `(A1, B1)`!
  let GA : SimpleGraph (StellVert V) :=
    singleEdgeGraph (origVert d0) (origVert b0) ⊔
    triangleCap (origVert d0) (origVert b0) (fVert f) ⊔
    singleEdgeGraph (origVert b0) (origVert b1)
  let GB : SimpleGraph (StellVert V) :=
    singleEdgeGraph (origVert b1) (fVert f) ⊔
    singleEdgeGraph (origVert b1) (origVert d0)
  have hext_tri : ExtendableStellation W1.G W1.verts W1.innerFaces GA GB := by
    have htri := extendableStellation_singleTri hd0_ne_b0 hb0_ne_b1 hb1_ne_d0 hf_eq true false
    dsimp only at htri
    simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq] at htri
    rw [← hW1_verts, ← hW1_faces, ← hW1_G] at htri
    exact htri
  have hext : ExtendableStellation T_cur.G T_cur.verts T_cur.innerFaces (B1 ⊔ GA) (A1 ⊔ GB) := by
    apply hext1.symm.of_union hext_tri (by rw [sup_comm, hsup])
      (by rw [Finset.union_comm, hverts_union]) hfaces_disj.symm
      (by rw [Finset.union_comm, hfaces_union])
    intro u v h2uv h1uv
    have hu_in : u ∈ ({d0, b1} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨(W1.hsupp h1uv).1, (W2.hsupp h2uv).1⟩
    have hv_in : v ∈ ({d0, b1} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨(W1.hsupp h1uv).2, (W2.hsupp h2uv).2⟩
    have hne_uv : u ≠ v := W1.G.ne_of_adj h1uv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    have hB1_not : ¬ B1.Adj (origVert d0) (origVert b1) := hext1.not_adj_right_of_left hA1_side.1
    have hGA_not : ¬ GA.Adj (origVert d0) (origVert b1) :=
      hext_tri.not_adj_left_of_right (Or.inr (singleEdgeGraph_self_adj (fun h => hb1_ne_d0 (Sum.inl.inj h))).symm)
    rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
    · exact (hne_uv rfl).elim
    · exact ⟨fun h => (hB1_not h).elim, fun h => (hGA_not h).elim⟩
    · exact ⟨fun h => (hB1_not h.symm).elim, fun h => (hGA_not h.symm).elim⟩
    · exact (hne_uv rfl).elim
  -- Build `GA` as COG + ConnectedOn + IsSide(d0, b0) + IsCOGBridge(b0, b1)
  have hd0_ne_b0' : origVert d0 ≠ origVert b0 := fun h => hd0_ne_b0 (Sum.inl.inj h)
  have hb0_ne_b1' : origVert b0 ≠ origVert b1 := fun h => hb0_ne_b1 (Sum.inl.inj h)
  let S1 : Set (StellVert V) := (stellVerts W1.verts W1.innerFaces : Set (StellVert V))
  have hS1_eq : S1 = {origVert d0, origVert b0, origVert b1, fVert f} := by
    simp only [S1, hW1_verts, hW1_faces]; ext x; cases x <;> simp [stellVerts]
  have h0_br := singleEdge_isCOGBridge hd0_ne_b0'
  have h0_supp : SupportedOn (singleEdgeGraph (origVert d0) (origVert b0)) {origVert d0, origVert b0} :=
    singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl)
  have hf_not0 : fVert f ∉ ({origVert d0, origVert b0} : Set (StellVert V)) := by simp
  have hg1 := (singleEdge_isCOG hd0_ne_b0').attachTriangle_cap h0_supp h0_br.isSide hf_not0
  have hsupp1 : SupportedOn (singleEdgeGraph (origVert d0) (origVert b0) ⊔
      triangleCap (origVert d0) (origVert b0) (fVert f)) {origVert d0, origVert b0, fVert f} := fun x y h => by
    rcases h with h | h
    · exact singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr (Or.inl rfl)) h
    · exact triangleCap_supportedOn (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h
  have hb1_not1 : origVert b1 ∉ ({origVert d0, origVert b0, fVert f} : Set (StellVert V)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
    rintro (h | h); exact hb1_ne_d0 h; exact hb0_ne_b1 h.symm
  have hg2 := hg1.1.attachPendantEdge hsupp1 (Or.inr (Or.inl rfl)) hb1_not1
  have hGA_conn : ConnectedOn GA S1 := by
    rw [hS1_eq]
    have h1a : GA.Adj (origVert b0) (origVert d0) := Or.inl (Or.inl (singleEdgeGraph_self_adj hd0_ne_b0').symm)
    have h1b : GA.Adj (origVert b0) (origVert b1) := Or.inr (singleEdgeGraph_self_adj hb0_ne_b1')
    have h1f : GA.Adj (origVert b0) (fVert f) := Or.inl (Or.inr (Or.inr (singleEdgeGraph_self_adj Sum.inl_ne_inr)))
    refine ⟨⟨origVert b0, Or.inr (Or.inl rfl)⟩, fun x hx y hy => ?_⟩
    have hr : ∀ z ∈ ({origVert d0, origVert b0, origVert b1, fVert f} : Set (StellVert V)),
        GA.Reachable (origVert b0) z := by
      rintro z (rfl | rfl | rfl | rfl)
      · exact h1a.reachable
      · exact Reachable.rfl
      · exact h1b.reachable
      · exact h1f.reachable
    exact (hr x hx).symm.trans (hr y hy)
  have hS2_inter_S1 : S2 ∩ S1 = {origVert d0, origVert b1} := by
    rw [← Finset.coe_inter, stellVerts_inter_of_disj_faces hfaces_disj.symm,
        Finset.inter_comm W2.verts, hverts_inter]
    ext x; cases x <;> simp
  have hS2_union_S1 : S2 ∪ S1 = (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
    rw [← Finset.coe_union, stellVerts_union, Finset.union_comm W2.verts, hverts_union,
        Finset.union_comm W2.innerFaces, hfaces_union]
  have hA_glue := hB1_cog.glue_twoComp_to_conn hg2.1 hext1.hsuppB hext_tri.hsuppA
    hS2_inter_S1 hB1_2comp hGA_conn
  -- For `B = A1 ⊔ GB`: `d0-b1` is ALREADY in `A1`, so `A1 ⊔ GB = A1 ⊔ singleEdgeGraph (origVert b1) (fVert f)`!
  have hB_simp : A1 ⊔ GB = A1 ⊔ singleEdgeGraph (origVert b1) (fVert f) := by
    have hle : singleEdgeGraph (origVert b1) (origVert d0) ≤ A1 := fun x y hxy => by
      rcases hxy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hA1_side.1.symm
      · exact hA1_side.1
    calc A1 ⊔ GB = (A1 ⊔ singleEdgeGraph (origVert b1) (origVert d0)) ⊔ singleEdgeGraph (origVert b1) (fVert f) := by
            simp only [GB]; ac_rfl
      _ = A1 ⊔ singleEdgeGraph (origVert b1) (fVert f) := by rw [sup_eq_left.mpr hle]
  have hb1_S2 : origVert b1 ∈ S2 := (hext1.hsuppA hA1_side.1).2
  have hf_not_S2 : fVert f ∉ S2 := fun hf' => by
    simp only [S2, Finset.mem_coe, fVert_mem_stellVerts] at hf'
    exact Finset.disjoint_left.mp hfaces_disj hf_W1 hf'
  have hB_pen := hA1_cog.attachPendantEdge hext1.hsuppA hb1_S2 hf_not_S2
  have hB_conn_rest : ConnectedOn (A1 ⊔ singleEdgeGraph (origVert b1) (fVert f)) (S2 ∪ {fVert f}) := by
    have hU : S2 ∪ {fVert f} = S2 ∪ {origVert b1, fVert f} := by
      ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr rfl)
      · rintro (h | rfl | rfl); exact Or.inl h; exact Or.inl hb1_S2; exact Or.inr rfl
    rw [hU]
    exact ConnectedOn.of_sup_overlap hA1_conn (singleEdge_connectedOn Sum.inl_ne_inr) hb1_S2 (Or.inl rfl)
  have hB_supp_rest : SupportedOn (A1 ⊔ singleEdgeGraph (origVert b1) (fVert f)) (S2 ∪ {fVert f}) := fun x y h => by
    rcases h with h | h
    · exact ⟨Or.inl (hext1.hsuppA h).1, Or.inl (hext1.hsuppA h).2⟩
    · exact singleEdgeGraph_supportedOn (Or.inl hb1_S2) (Or.inr rfl) h
  have hb0_not_rest : origVert b0 ∉ S2 ∪ {fVert f} := by
    rintro (h | h)
    · simp only [S2, Finset.mem_coe, origVert_mem_stellVerts] at h; exact hb0_not_W2 h
    · exact Sum.inl_ne_inr h
  have hS_all_split : (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) =
      insert (origVert b0) (S2 ∪ {fVert f}) := by
    rw [← hS2_union_S1, hS1_eq]
    have hd0_S2 : origVert d0 ∈ S2 := (hext1.hsuppA hA1_side.1).1
    ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl hd0_S2)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hb1_S2)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | h | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hbq_S2 : origVert (b_path[b_path.length - 1]'(by omega)) ∈ S2 := by
    have hbr := hA1_c_br 0 (by omega)
    rw [← pre.hbc_end] at hbr
    exact (hext1.hsuppA hbr.1).1
  have hB_2comp : HasTwoCompsSep (A1 ⊔ GB) (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V))
      (origVert b0) (origVert (b_path[b_path.length - 1]'(by omega))) := by
    rw [hB_simp, hS_all_split]
    refine ⟨Or.inl rfl, Or.inr (Or.inl hbq_S2), ?_, ?_⟩
    · intro hr
      obtain ⟨p⟩ := hr
      have hwalk_bad : ∀ {u v : StellVert V}, (A1 ⊔ singleEdgeGraph (origVert b1) (fVert f)).Walk u v →
          u = origVert b0 → v ∈ S2 ∪ {fVert f} → False := by
        intro u v q hu hv
        cases q with
        | nil => exact hb0_not_rest (hu ▸ hv)
        | cons hadj _ => exact hb0_not_rest (hu ▸ (hB_supp_rest hadj).1)
      exact hwalk_bad p rfl (Or.inl hbq_S2)
    · intro z hz
      rcases hz with rfl | hz'
      · exact Or.inl Reachable.rfl
      · exact Or.inr (hB_conn_rest.2 z hz' (origVert (b_path[b_path.length - 1]'(by omega))) (Or.inl hbq_S2))
  refine ⟨B1 ⊔ GA, A1 ⊔ GB, ⟨hext, hA_glue.1, hB_simp.symm ▸ hB_pen.1, hS2_union_S1 ▸ hA_glue.2.1,
    hB_2comp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hA_glue.2.2.2.1 _ _ hB1_a1ds
  · intro i hi _; exact hA_glue.2.2.2.1 _ _ (hB1_d_br i hi)
  · rw [pre.hab_end]
    exact hA_glue.2.2.2.2.1 _ _ (hg2.2.2.1 _ _ (hg1.2.2.2.2.2 h0_br))
  · intro i hi hiy; omega
  · intro j hj
    cases j with
    | zero => exact hA_glue.2.2.2.2.2 _ _ hg2.2.1
    | succ j1 => exact hA_glue.2.2.2.1 _ _ (hB1_b_br (j1 + 1) hj (by omega))
  · intro k hk; rw [hB_simp]; exact hB_pen.2.2.2 _ _ (hA1_c_br k hk)

/-! ### Shared Case 2.2 Sub-Precondition Lemmas (`z = x` and `z = x - 1`) -/

/-- Shared precondition preservation when `z = x` and `y < w < a_path.length` (Cases 2.2.1 & 2.2.3). -/
lemma case22_preconds_same_x (T_cur W_top W2 T_sub : WTriangulation V)
    {a_path b_path c_path d_path : List V} {x y w : ℕ}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)
    (hyw : y < w) (hw : w < a_path.length)
    (hW1_outer : W_top.outerCycle =
      T_cur.outerArc (pre.idxD x le_rfl pre.hx) (pre.idxA w (by omega) hw))
    (hW2_outer : W2.outerCycle =
      T_cur.outerArc (pre.idxA w (by omega) hw) (pre.idxD x le_rfl pre.hx))
    (hW2_le : W2.G ≤ T_cur.G) (hsup : W_top.G ⊔ W2.G = T_cur.G)
    (hverts_inter : W_top.verts ∩ W2.verts = {d_path[x]'pre.hx, a_path[w]'hw})
    (hfaces_union : W_top.innerFaces ∪ W2.innerFaces = T_cur.innerFaces)
    (hT_V : T_sub.verts = W2.verts) (hT_G : T_sub.G = W2.G) (hT_F : T_sub.innerFaces = W2.innerFaces)
    (hT_len : T_sub.outerCycle.length = W2.outerCycle.length)
    (hT_get : ∀ (m : ℕ) (hm : m < T_sub.outerCycle.length),
      T_sub.outerCycle[m]'hm =
        W2.outerCycle[(((a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1)) + m) %
          W2.outerCycle.length]'(Nat.mod_lt _ (by have := W2.houter_len; omega))) :
    Prop14Preconds T_sub a_path b_path c_path d_path x w := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len; have hd := pre.hd_pos
  have hx := pre.hx; have hy1 := pre.hy1; have hy := pre.hy; have ho := pre.outer_len
  let iu := pre.idxD x le_rfl hx
  let iv := pre.idxA w (by omega) hw
  change W_top.outerCycle = T_cur.outerArc iu iv at hW1_outer
  change W2.outerCycle = T_cur.outerArc iv iu at hW2_outer
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at this; omega
  have hd_uv : outerDist iu iv = 1 + (w - y) := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
    have h1 : 1 + (d_path.length - x) + (w - y) + T_cur.outerCycle.length - (d_path.length - x) =
        (1 + (w - y)) + T_cur.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_vu : outerDist iv iu =
      (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) + (d_path.length - x) := by
    have := outerDist_add_symm hne; omega
  have hW2_len : W2.outerCycle.length =
      1 + (d_path.length - x) + (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) := by
    rw [hW2_outer, T_cur.outerArc_length, hd_vu]; omega
  let shift := (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1)
  have houter : T_sub.outerCycle =
      [a_path[0]'(by omega)] ++ (d_path.drop x).reverse ++ (a_path.drop w).dropLast ++
      b_path.dropLast ++ c_path.dropLast := by
    apply List.ext_getElem
    · simp only [hT_len, hW2_len, List.length_append, List.length_singleton,
        List.length_reverse, List.length_dropLast, List.length_drop]; omega
    · intro m hm1 hm2
      rw [hT_get m hm1]
      have hm_lt : m < 1 + (d_path.length - x) + (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) := by
        omega
      by_cases h0 : m = 0
      · subst h0
        have hpos : (shift + 0) % W2.outerCycle.length = shift := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by dsimp [shift]; omega)]
        simp_rw [show (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) = shift from rfl, hpos, hW2_outer]
        rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iv.val + shift) % T_cur.outerCycle.length = 0 := by
          have : iv.val + shift = T_cur.outerCycle.length := by
            simp only [iv, shift, Prop14Preconds.idxA]; omega
          rw [this, Nat.mod_self]
        simp_rw [hmod]
        have ha0 := pre.get_idxA0
        simp only [Prop14Preconds.idxA0, List.get_eq_getElem] at ha0; rw [ha0]
        simp
      · by_cases h1 : m < 1 + (d_path.length - x)
        · have hpos : (shift + m) % W2.outerCycle.length = shift + m := Nat.mod_eq_of_lt (by dsimp [shift]; omega)
          simp_rw [show (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) = shift from rfl, hpos, hW2_outer]
          rw [T_cur.outerArc_getElem, List.get_eq_getElem]
          have hmod : (iv.val + (shift + m)) % T_cur.outerCycle.length = d_path.length - (d_path.length - m) := by
            have : iv.val + (shift + m) = m + T_cur.outerCycle.length := by
              simp only [iv, shift, Prop14Preconds.idxA]; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          simp_rw [hmod]
          have hd1 := pre.get_idxD (d_path.length - m) (by omega) (by omega)
          simp only [Prop14Preconds.idxD, List.get_eq_getElem] at hd1; rw [hd1]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
              List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
              List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_drop]; omega),
              List.getElem_append_right (by simp only [List.length_singleton]; omega),
              List.getElem_reverse, List.getElem_drop]
          congr 1; simp only [List.length_drop, List.length_singleton]; omega
        · have hpos : (shift + m) % W2.outerCycle.length = m - (1 + (d_path.length - x)) := by
            have : shift + m = (m - (1 + (d_path.length - x))) + W2.outerCycle.length := by
              dsimp [shift]; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp_rw [show (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) = shift from rfl, hpos, hW2_outer]
          rw [T_cur.outerArc_getElem, List.get_eq_getElem]
          let r := m - (1 + (d_path.length - x))
          change T_cur.outerCycle[(iv.val + r) % T_cur.outerCycle.length]'_ = _
          by_cases h2 : r < a_path.length - 1 - w
          · have hmod : (iv.val + r) % T_cur.outerCycle.length =
                1 + (d_path.length - x) + (w + r - y) := by
              simp only [iv, r, Prop14Preconds.idxA]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp_rw [hmod]
            have ha1 := pre.get_idxA (w + r) (by omega) (by dsimp [r]; omega)
            simp only [Prop14Preconds.idxA, List.get_eq_getElem] at ha1; rw [ha1]
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_drop]; omega),
                List.getElem_dropLast, List.getElem_drop]
            congr 1; simp only [r, List.length_append, List.length_singleton, List.length_reverse, List.length_drop]
          · by_cases h3 : r < (a_path.length - 1 - w) + (b_path.length - 1)
            · have hmod : (iv.val + r) % T_cur.outerCycle.length =
                  1 + (d_path.length - x) + (a_path.length - 1 - y) + (r - (a_path.length - 1 - w)) := by
                simp only [iv, r, Prop14Preconds.idxA]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp_rw [hmod]
              have hb1 := pre.get_idxB (r - (a_path.length - 1 - w)) (by dsimp [r]; omega)
              simp only [Prop14Preconds.idxB, List.get_eq_getElem] at hb1; rw [hb1]
              rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                  List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                  List.getElem_dropLast]
              congr 1; simp only [r, List.length_append, List.length_singleton, List.length_reverse,
                List.length_dropLast, List.length_drop]; omega
            · have hmod : (iv.val + r) % T_cur.outerCycle.length =
                  (1 + (d_path.length - x) + (a_path.length - 1 - y) + (b_path.length - 1) +
                    (r - ((a_path.length - 1 - w) + (b_path.length - 1)))) % T_cur.outerCycle.length := by
                congr 1; simp only [iv, r, Prop14Preconds.idxA]; omega
              simp_rw [hmod]
              have hc1 := pre.get_idxC (r - ((a_path.length - 1 - w) + (b_path.length - 1))) (by dsimp [r]; omega)
              simp only [Prop14Preconds.idxC, List.get_eq_getElem] at hc1; rw [hc1]
              rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                  List.getElem_dropLast]
              congr 1; simp only [r, List.length_append, List.length_singleton, List.length_reverse,
                List.length_dropLast, List.length_drop]; omega
  -- `b_path[1] ∈ W2.verts \ W_top.verts`, so `hd0_face` lies in `W2.innerFaces`!
  have hb1_W2 : b_path[1]'(by omega) ∈ W2.verts := by
    apply W2.outerCycle_subset_verts
    rw [hW2_outer, List.mem_toFinset]
    refine List.mem_iff_getElem.mpr ⟨(a_path.length - 1 - w) + 1, by rw [T_cur.outerArc_length, hd_vu]; omega, ?_⟩
    rw [T_cur.outerArc_getElem, List.get_eq_getElem]
    have hmod : (iv.val + ((a_path.length - 1 - w) + 1)) % T_cur.outerCycle.length = (pre.idxB 1 (by omega)).val := by
      simp only [iv, Prop14Preconds.idxA, Prop14Preconds.idxB]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp_rw [hmod]; exact pre.get_idxB 1 (by omega)
  have hb1_not_Wtop : b_path[1]'(by omega) ∉ W_top.verts := fun h => by
    have hmem : b_path[1]'(by omega) ∈ ({d_path[x]'hx, a_path[w]'hw} : Finset V) :=
      hverts_inter ▸ Finset.mem_inter.mpr ⟨h, hb1_W2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxB 1 (by omega)).trans (h1.trans (pre.get_idxD x le_rfl hx).symm)))
      simp only [Prop14Preconds.idxB, Prop14Preconds.idxD] at hfin; omega
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxB 1 (by omega)).trans (h1.trans (pre.get_idxA w (by omega) hw).symm)))
      simp only [Prop14Preconds.idxB, Prop14Preconds.idxA] at hfin; omega
  have hd0_face_W2 : ∃ tr ∈ W2.innerFaces,
      tr.1 = {b_path[0]'(by omega), b_path[1]'(by omega), d_path[0]'(by omega)} := by
    obtain ⟨tr, htr, htr_eq⟩ := pre.hd0_face
    rw [← hfaces_union, Finset.mem_union] at htr
    rcases htr with h1 | h2
    · exact (hb1_not_Wtop (W_top.innerFace_subset_verts h1 (by rw [htr_eq]; simp))).elim
    · exact ⟨tr, h2, htr_eq⟩
  have hd0_W2 : d_path[0]'(by omega) ∈ W2.verts := by
    obtain ⟨tr, htr, htr_eq⟩ := hd0_face_W2
    exact W2.innerFace_subset_verts htr (by rw [htr_eq]; simp)
  have hd_not_inter : ∀ (k : ℕ) (hk : k < x), d_path[k]'(by omega) ∉ ({d_path[x]'hx, a_path[w]'hw} : Finset V) := by
    intro k hk hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp pre.hd_nodup)
        (h1 : d_path.get ⟨k, by omega⟩ = d_path.get ⟨x, hx⟩))
      dsimp at hfin; omega
    · exact (pre.hd_int k hk).2 (by rw [h1, ← pre.get_idxA w (by omega) hw]; exact List.get_mem _ _)
  have hd_in_W2 : ∀ (k : ℕ) (hk : k ≤ x), d_path[k]'(by omega) ∈ W2.verts := by
    intro k; induction k with
    | zero => intro _; exact hd0_W2
    | succ m ihm =>
      intro hm
      have hm2 : d_path[m]'(by omega) ∈ W2.verts := ihm (by omega)
      have hm_not_top : d_path[m]'(by omega) ∉ W_top.verts := fun ht =>
        hd_not_inter m (by omega) (hverts_inter ▸ Finset.mem_inter.mpr ⟨ht, hm2⟩)
      have hadj : (W_top.G ⊔ W2.G).Adj (d_path[m]'(by omega)) (d_path[m + 1]'(by omega)) :=
        hsup.symm ▸ pre.hd_adj m (by omega)
      rcases hadj with h1 | h2
      · exact (hm_not_top (W_top.hsupp h1).1).elim
      · exact (W2.hsupp h2).2
  have hd_not_Wtop : ∀ (k : ℕ) (hk : k < x), d_path[k]'(by omega) ∉ W_top.verts :=
    fun k hk ht => hd_not_inter k hk (hverts_inter ▸ Finset.mem_inter.mpr ⟨ht, hd_in_W2 k (by omega)⟩)
  have ha_mid_not_W2 : ∀ (m : ℕ) (hmy : y ≤ m) (hmw : m < w), a_path[m]'(by omega) ∉ W2.verts := by
    intro m hmy hmw hm2
    have hm_top : a_path[m]'(by omega) ∈ W_top.verts := by
      apply W_top.outerCycle_subset_verts
      rw [hW1_outer, List.mem_toFinset]
      refine List.mem_iff_getElem.mpr ⟨1 + (m - y), by rw [T_cur.outerArc_length, hd_uv]; omega, ?_⟩
      rw [T_cur.outerArc_getElem, List.get_eq_getElem]
      have hmod : (iu.val + (1 + (m - y))) % T_cur.outerCycle.length = (pre.idxA m hmy (by omega)).val := by
        simp only [iu, Prop14Preconds.idxD, Prop14Preconds.idxA]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp_rw [hmod]; exact pre.get_idxA m hmy (by omega)
    have hmem : a_path[m]'(by omega) ∈ ({d_path[x]'hx, a_path[w]'hw} : Finset V) :=
      hverts_inter ▸ Finset.mem_inter.mpr ⟨hm_top, hm2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxA m hmy (by omega)).trans (h1.trans (pre.get_idxD x le_rfl hx).symm)))
      simp only [Prop14Preconds.idxA, Prop14Preconds.idxD] at hfin; omega
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxA m hmy (by omega)).trans (h1.trans (pre.get_idxA w (by omega) hw).symm)))
      simp only [Prop14Preconds.idxA] at hfin; omega
  exact
    { ha_len := ha, hb_len := hb, hc_len := hc, hd_pos := hd
      hx := hx, hy1 := by omega, hy := hw
      hab_end := pre.hab_end, hbc_end := pre.hbc_end, hca_end := pre.hca_end
      houter := houter, hd_nodup := pre.hd_nodup
      ha_chordless := fun i j hj hiw hab h => pre.ha_chordless i j hj (by omega) hab (hW2_le (hT_G ▸ h))
      hb_chordless := fun i j hj hab h => pre.hb_chordless i j hj hab (hW2_le (hT_G ▸ h))
      hc_chordless := fun i j hj hab h => pre.hc_chordless i j hj hab (hW2_le (hT_G ▸ h))
      hd_chordless := fun i j hj hab h => pre.hd_chordless i j hj hab (hW2_le (hT_G ▸ h))
      hd_no_a1_chord := fun k hk h => pre.hd_no_a1_chord k hk (hW2_le (hT_G ▸ h))
      hd_adj := fun k hk => by
        rw [hT_G]
        by_cases hkx : k < x
        · rcases (hsup.symm ▸ pre.hd_adj k hk : (W_top.G ⊔ W2.G).Adj _ _) with h1 | h2
          · exact (hd_not_Wtop k hkx (W_top.hsupp h1).1).elim
          · exact h2
        · -- `x ≤ k`: `d_k` and `d_{k+1}` are consecutive on `T_sub.outerCycle`!
          have h1 := W2.houter_adj ⟨shift + (d_path.length - 1 - k), by dsimp [shift]; omega⟩
          have hnext : cycNext W2.houter_len ⟨shift + (d_path.length - 1 - k), by dsimp [shift]; omega⟩ =
              ⟨shift + (d_path.length - k), by dsimp [shift]; omega⟩ := by
            apply Fin.ext; simp only [cycNext, hW2_len]
            rw [Nat.mod_eq_of_lt (by dsimp [shift]; omega)]; dsimp [shift]; omega
          rw [hnext] at h1
          have hget : ∀ (m : ℕ) (hmx : x ≤ m) (hm : m < d_path.length),
              W2.outerCycle.get ⟨shift + (d_path.length - m), by dsimp [shift]; omega⟩ = d_path[m]'hm := fun m hmx hm => by
            simp only [List.get_eq_getElem]; simp_rw [hW2_outer]; rw [T_cur.outerArc_getElem, List.get_eq_getElem]
            have hmod : (iv.val + (shift + (d_path.length - m))) % T_cur.outerCycle.length = d_path.length - m := by
              have : iv.val + (shift + (d_path.length - m)) = (d_path.length - m) + T_cur.outerCycle.length := by
                simp only [iv, shift, Prop14Preconds.idxA]; omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp_rw [hmod]; exact pre.get_idxD m hmx hm
          have ha' := hget (k + 1) (by omega) hk
          have hb' := hget k (by omega) (by omega)
          have hidx_eq : d_path.length - (k + 1) = d_path.length - 1 - k := by omega
          simp_rw [← hidx_eq] at h1
          rw [ha', hb'] at h1; exact h1.symm
      hd_int := fun k hk => by
        refine ⟨hT_V.symm ▸ hd_in_W2 k (by omega), fun hmem => (pre.hd_int k hk).2 ?_⟩
        have hsub : ∀ v ∈ T_sub.outerCycle, v ∈ T_cur.outerCycle := by
          intro v hv
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
          rw [hT_get m hm]; simp_rw [hW2_outer]; rw [T_cur.outerArc_getElem, List.get_eq_getElem]
          exact List.get_mem _ _
        exact hsub _ hmem
      hd0_b1 := by
        obtain ⟨tr, htr, htr_eq⟩ := hd0_face_W2
        rw [hT_G]; exact W2.innerFace_edges htr _ (by rw [htr_eq]; simp) _ (by rw [htr_eq]; simp)
          (T_cur.G.ne_of_adj pre.hd0_b1)
      hd0_b2 := by
        obtain ⟨tr, htr, htr_eq⟩ := hd0_face_W2
        rw [hT_G]; exact W2.innerFace_edges htr _ (by rw [htr_eq]; simp) _ (by rw [htr_eq]; simp)
          (T_cur.G.ne_of_adj pre.hd0_b2)
      hd0_face := hT_F.symm ▸ hd0_face_W2
      hprev_a_nbr := fun k hk => by
        obtain ⟨m, hm, hmy, hadj⟩ := pre.hprev_a_nbr k hk
        have h2 : W2.G.Adj (d_path[k]'(by omega)) (a_path[m]'hm) := by
          rcases (hsup.symm ▸ hadj : (W_top.G ⊔ W2.G).Adj _ _) with h1 | h2
          · exact (hd_not_Wtop k hk (W_top.hsupp h1).1).elim
          · exact h2
        have hmw : w ≤ m := by
          by_contra hlt; push Not at hlt
          exact ha_mid_not_W2 m hmy hlt (W2.hsupp h2).2
        exact ⟨m, hm, hmw, hT_G.symm ▸ h2⟩ }

/-- Shared precondition preservation when `0 < x`, `z = x - 1`, and `y ≤ w < a_path.length`
(Cases 2.2.2 & 2.2.4). -/
lemma case22_preconds_prev_x (T_cur W_top W2 T_sub : WTriangulation V)
    {a_path b_path c_path d_path : List V} {x y w : ℕ}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)
    (hx_pos : 0 < x) (hyw : y ≤ w) (hw : w < a_path.length)
    (hW1_outer : W_top.outerCycle =
      T_cur.outerArc (pre.idxD x le_rfl pre.hx) (pre.idxA w hyw hw) ++ [d_path[x - 1]'(by have := pre.hx; omega)])
    (hW2_outer : W2.outerCycle =
      T_cur.outerArc (pre.idxA w hyw hw) (pre.idxD x le_rfl pre.hx) ++ [d_path[x - 1]'(by have := pre.hx; omega)])
    (hW2_le : W2.G ≤ T_cur.G) (hsup : W_top.G ⊔ W2.G = T_cur.G)
    (hverts_inter : W_top.verts ∩ W2.verts =
      ([d_path[x]'pre.hx, d_path[x - 1]'(by have := pre.hx; omega), a_path[w]'hw] : List V).toFinset)
    (hfaces_union : W_top.innerFaces ∪ W2.innerFaces = T_cur.innerFaces)
    (hT_V : T_sub.verts = W2.verts) (hT_G : T_sub.G = W2.G) (hT_F : T_sub.innerFaces = W2.innerFaces)
    (hT_len : T_sub.outerCycle.length = W2.outerCycle.length)
    (hT_get : ∀ (m : ℕ) (hm : m < T_sub.outerCycle.length),
      T_sub.outerCycle[m]'hm =
        W2.outerCycle[(((a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1)) + m) %
          W2.outerCycle.length]'(Nat.mod_lt _ (by have := W2.houter_len; omega))) :
    Prop14Preconds T_sub a_path b_path c_path d_path (x - 1) w := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len; have hd := pre.hd_pos
  have hx := pre.hx; have hy1 := pre.hy1; have hy := pre.hy; have ho := pre.outer_len
  let iu := pre.idxD x le_rfl hx
  let iv := pre.idxA w hyw hw
  let dz := d_path[x - 1]'(by omega)
  change W_top.outerCycle = T_cur.outerArc iu iv ++ [dz] at hW1_outer
  change W2.outerCycle = T_cur.outerArc iv iu ++ [dz] at hW2_outer
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at this; omega
  have hd_uv : outerDist iu iv = 1 + (w - y) := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
    have h1 : 1 + (d_path.length - x) + (w - y) + T_cur.outerCycle.length - (d_path.length - x) =
        (1 + (w - y)) + T_cur.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_vu : outerDist iv iu =
      (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) + (d_path.length - x) := by
    have := outerDist_add_symm hne; omega
  have hW2_len : W2.outerCycle.length =
      1 + (d_path.length - (x - 1)) + (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) := by
    rw [hW2_outer, List.length_append, T_cur.outerArc_length, hd_vu]; simp; omega
  let shift := (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1)
  have houter : T_sub.outerCycle =
      [a_path[0]'(by omega)] ++ (d_path.drop (x - 1)).reverse ++ (a_path.drop w).dropLast ++
      b_path.dropLast ++ c_path.dropLast := by
    apply List.ext_getElem
    · simp only [hT_len, hW2_len, List.length_append, List.length_singleton,
        List.length_reverse, List.length_dropLast, List.length_drop]; omega
    · intro m hm1 hm2
      rw [hT_get m hm1]
      have hm_lt : m < 1 + (d_path.length - (x - 1)) + (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) := by
        omega
      by_cases h0 : m = 0
      · subst h0
        have hpos : (shift + 0) % W2.outerCycle.length = shift := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by dsimp [shift]; omega)]
        simp_rw [show (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) = shift from rfl, hpos, hW2_outer]
        rw [List.getElem_append_left (by rw [T_cur.outerArc_length, hd_vu]; omega), T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iv.val + shift) % T_cur.outerCycle.length = 0 := by
          have : iv.val + shift = T_cur.outerCycle.length := by
            simp only [iv, shift, Prop14Preconds.idxA]; omega
          rw [this, Nat.mod_self]
        simp_rw [hmod]
        have ha0 := pre.get_idxA0
        simp only [Prop14Preconds.idxA0, List.get_eq_getElem] at ha0; rw [ha0]
        simp
      · by_cases h1 : m < 1 + (d_path.length - x)
        · have hpos : (shift + m) % W2.outerCycle.length = shift + m := Nat.mod_eq_of_lt (by dsimp [shift]; omega)
          simp_rw [show (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) = shift from rfl, hpos, hW2_outer]
          rw [List.getElem_append_left (by rw [T_cur.outerArc_length, hd_vu]; omega), T_cur.outerArc_getElem, List.get_eq_getElem]
          have hmod : (iv.val + (shift + m)) % T_cur.outerCycle.length = d_path.length - (d_path.length - m) := by
            have : iv.val + (shift + m) = m + T_cur.outerCycle.length := by
              simp only [iv, shift, Prop14Preconds.idxA]; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          simp_rw [hmod]
          have hd1 := pre.get_idxD (d_path.length - m) (by omega) (by omega)
          simp only [Prop14Preconds.idxD, List.get_eq_getElem] at hd1; rw [hd1]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
              List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
              List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_drop]; omega),
              List.getElem_append_right (by simp only [List.length_singleton]; omega),
              List.getElem_reverse, List.getElem_drop]
          congr 1; simp only [List.length_drop, List.length_singleton]; omega
        · by_cases h1b : m = 1 + (d_path.length - x)
          · have hpos : (shift + m) % W2.outerCycle.length = shift + (1 + (d_path.length - x)) := by
              rw [h1b, Nat.mod_eq_of_lt (by dsimp [shift]; omega)]
            simp_rw [show (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) = shift from rfl, hpos, hW2_outer]
            rw [List.getElem_append_right (by rw [T_cur.outerArc_length, hd_vu]; omega)]
            simp_rw [show shift + (1 + (d_path.length - x)) - (T_cur.outerArc iv iu).length = 0 by
              rw [T_cur.outerArc_length, hd_vu]; dsimp [shift]; omega]
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_drop]; omega),
                List.getElem_append_right (by simp only [List.length_singleton]; omega),
                List.getElem_reverse, List.getElem_drop]
            simp only [List.getElem_singleton, dz]; congr 1
            simp only [List.length_drop, List.length_singleton]; omega
          · have hpos : (shift + m) % W2.outerCycle.length = m - (1 + (d_path.length - (x - 1))) := by
              have : shift + m = (m - (1 + (d_path.length - (x - 1)))) + W2.outerCycle.length := by
                dsimp [shift]; omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp_rw [show (a_path.length - 1 - w) + (b_path.length - 1) + (c_path.length - 1) = shift from rfl, hpos, hW2_outer]
            rw [List.getElem_append_left (by rw [T_cur.outerArc_length, hd_vu]; omega), T_cur.outerArc_getElem, List.get_eq_getElem]
            let r := m - (1 + (d_path.length - (x - 1)))
            change T_cur.outerCycle[(iv.val + r) % T_cur.outerCycle.length]'_ = _
            by_cases h2 : r < a_path.length - 1 - w
            · have hmod : (iv.val + r) % T_cur.outerCycle.length =
                  1 + (d_path.length - x) + (w + r - y) := by
                simp only [iv, r, Prop14Preconds.idxA]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp_rw [hmod]
              have ha1 := pre.get_idxA (w + r) (by omega) (by dsimp [r]; omega)
              simp only [Prop14Preconds.idxA, List.get_eq_getElem] at ha1; rw [ha1]
              rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                  List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                  List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_drop]; omega),
                  List.getElem_dropLast, List.getElem_drop]
              congr 1; simp only [r, List.length_append, List.length_singleton, List.length_reverse, List.length_drop]
            · by_cases h3 : r < (a_path.length - 1 - w) + (b_path.length - 1)
              · have hmod : (iv.val + r) % T_cur.outerCycle.length =
                    1 + (d_path.length - x) + (a_path.length - 1 - y) + (r - (a_path.length - 1 - w)) := by
                  simp only [iv, r, Prop14Preconds.idxA]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                simp_rw [hmod]
                have hb1 := pre.get_idxB (r - (a_path.length - 1 - w)) (by dsimp [r]; omega)
                simp only [Prop14Preconds.idxB, List.get_eq_getElem] at hb1; rw [hb1]
                rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                    List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                    List.getElem_dropLast]
                congr 1; simp only [r, List.length_append, List.length_singleton, List.length_reverse,
                  List.length_dropLast, List.length_drop]; omega
              · have hmod : (iv.val + r) % T_cur.outerCycle.length =
                    (1 + (d_path.length - x) + (a_path.length - 1 - y) + (b_path.length - 1) +
                      (r - ((a_path.length - 1 - w) + (b_path.length - 1)))) % T_cur.outerCycle.length := by
                  congr 1; simp only [iv, r, Prop14Preconds.idxA]; omega
                simp_rw [hmod]
                have hc1 := pre.get_idxC (r - ((a_path.length - 1 - w) + (b_path.length - 1))) (by dsimp [r]; omega)
                simp only [Prop14Preconds.idxC, List.get_eq_getElem] at hc1; rw [hc1]
                rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                    List.getElem_dropLast]
                congr 1; simp only [r, List.length_append, List.length_singleton, List.length_reverse,
                  List.length_dropLast, List.length_drop]; omega
  -- `b_path[1] ∈ W2.verts \ W_top.verts`, so `hd0_face` lies in `W2.innerFaces`!
  have hb1_W2 : b_path[1]'(by omega) ∈ W2.verts := by
    apply W2.outerCycle_subset_verts
    rw [hW2_outer, List.mem_toFinset, List.mem_append]; left
    refine List.mem_iff_getElem.mpr ⟨(a_path.length - 1 - w) + 1, by rw [T_cur.outerArc_length, hd_vu]; omega, ?_⟩
    rw [T_cur.outerArc_getElem, List.get_eq_getElem]
    have hmod : (iv.val + ((a_path.length - 1 - w) + 1)) % T_cur.outerCycle.length = (pre.idxB 1 (by omega)).val := by
      simp only [iv, Prop14Preconds.idxA, Prop14Preconds.idxB]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp_rw [hmod]; exact pre.get_idxB 1 (by omega)
  have hb1_not_Wtop : b_path[1]'(by omega) ∉ W_top.verts := fun h => by
    have hmem : b_path[1]'(by omega) ∈ ([d_path[x]'hx, dz, a_path[w]'hw] : List V).toFinset :=
      hverts_inter ▸ Finset.mem_inter.mpr ⟨h, hb1_W2⟩
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1 | h1
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxB 1 (by omega)).trans (h1.trans (pre.get_idxD x le_rfl hx).symm)))
      simp only [Prop14Preconds.idxB, Prop14Preconds.idxD] at hfin; omega
    · have hdz_no : dz ∉ T_cur.outerCycle := (pre.hd_int (x - 1) (by omega)).2
      exact hdz_no (by rw [← h1, ← pre.get_idxB 1 (by omega)]; exact List.get_mem _ _)
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxB 1 (by omega)).trans (h1.trans (pre.get_idxA w hyw hw).symm)))
      simp only [Prop14Preconds.idxB, Prop14Preconds.idxA] at hfin; omega
  have hd0_face_W2 : ∃ tr ∈ W2.innerFaces,
      tr.1 = {b_path[0]'(by omega), b_path[1]'(by omega), d_path[0]'(by omega)} := by
    obtain ⟨tr, htr, htr_eq⟩ := pre.hd0_face
    rw [← hfaces_union, Finset.mem_union] at htr
    rcases htr with h1 | h2
    · exact (hb1_not_Wtop (W_top.innerFace_subset_verts h1 (by rw [htr_eq]; simp))).elim
    · exact ⟨tr, h2, htr_eq⟩
  have hd0_W2 : d_path[0]'(by omega) ∈ W2.verts := by
    obtain ⟨tr, htr, htr_eq⟩ := hd0_face_W2
    exact W2.innerFace_subset_verts htr (by rw [htr_eq]; simp)
  have hd_not_inter : ∀ (k : ℕ) (hk : k < x - 1),
      d_path[k]'(by omega) ∉ ([d_path[x]'hx, dz, a_path[w]'hw] : List V).toFinset := by
    intro k hk hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1 | h1
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp pre.hd_nodup)
        (h1 : d_path.get ⟨k, by omega⟩ = d_path.get ⟨x, hx⟩))
      dsimp at hfin; omega
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp pre.hd_nodup)
        (h1 : d_path.get ⟨k, by omega⟩ = d_path.get ⟨x - 1, by omega⟩))
      dsimp at hfin; omega
    · exact (pre.hd_int k (by omega)).2 (by rw [h1, ← pre.get_idxA w hyw hw]; exact List.get_mem _ _)
  have hd_in_W2 : ∀ (k : ℕ) (hk : k ≤ x - 1), d_path[k]'(by omega) ∈ W2.verts := by
    intro k; induction k with
    | zero => intro _; exact hd0_W2
    | succ m ihm =>
      intro hm
      have hm2 : d_path[m]'(by omega) ∈ W2.verts := ihm (by omega)
      have hm_not_top : d_path[m]'(by omega) ∉ W_top.verts := fun ht =>
        hd_not_inter m (by omega) (hverts_inter ▸ Finset.mem_inter.mpr ⟨ht, hm2⟩)
      have hadj : (W_top.G ⊔ W2.G).Adj (d_path[m]'(by omega)) (d_path[m + 1]'(by omega)) :=
        hsup.symm ▸ pre.hd_adj m (by omega)
      rcases hadj with h1 | h2
      · exact (hm_not_top (W_top.hsupp h1).1).elim
      · exact (W2.hsupp h2).2
  have hd_not_Wtop : ∀ (k : ℕ) (hk : k < x - 1), d_path[k]'(by omega) ∉ W_top.verts :=
    fun k hk ht => hd_not_inter k hk (hverts_inter ▸ Finset.mem_inter.mpr ⟨ht, hd_in_W2 k (by omega)⟩)
  have ha_mid_not_W2 : ∀ (m : ℕ) (hmy : y ≤ m) (hmw : m < w), a_path[m]'(by omega) ∉ W2.verts := by
    intro m hmy hmw hm2
    have hm_top : a_path[m]'(by omega) ∈ W_top.verts := by
      apply W_top.outerCycle_subset_verts
      rw [hW1_outer, List.mem_toFinset, List.mem_append]; left
      refine List.mem_iff_getElem.mpr ⟨1 + (m - y), by rw [T_cur.outerArc_length, hd_uv]; omega, ?_⟩
      rw [T_cur.outerArc_getElem, List.get_eq_getElem]
      have hmod : (iu.val + (1 + (m - y))) % T_cur.outerCycle.length = (pre.idxA m hmy (by omega)).val := by
        simp only [iu, Prop14Preconds.idxD, Prop14Preconds.idxA]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp_rw [hmod]; exact pre.get_idxA m hmy (by omega)
    have hmem : a_path[m]'(by omega) ∈ ([d_path[x]'hx, dz, a_path[w]'hw] : List V).toFinset :=
      hverts_inter ▸ Finset.mem_inter.mpr ⟨hm_top, hm2⟩
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1 | h1
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxA m hmy (by omega)).trans (h1.trans (pre.get_idxD x le_rfl hx).symm)))
      simp only [Prop14Preconds.idxA, Prop14Preconds.idxD] at hfin; omega
    · have hdz_no : dz ∉ T_cur.outerCycle := (pre.hd_int (x - 1) (by omega)).2
      exact hdz_no (by rw [← h1, ← pre.get_idxA m hmy (by omega)]; exact List.get_mem _ _)
    · have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp T_cur.houter_nodup)
        ((pre.get_idxA m hmy (by omega)).trans (h1.trans (pre.get_idxA w hyw hw).symm)))
      simp only [Prop14Preconds.idxA] at hfin; omega
  exact
    { ha_len := ha, hb_len := hb, hc_len := hc, hd_pos := hd
      hx := by omega, hy1 := by omega, hy := hw
      hab_end := pre.hab_end, hbc_end := pre.hbc_end, hca_end := pre.hca_end
      houter := houter, hd_nodup := pre.hd_nodup
      ha_chordless := fun i j hj hiw hab h => pre.ha_chordless i j hj (by omega) hab (hW2_le (hT_G ▸ h))
      hb_chordless := fun i j hj hab h => pre.hb_chordless i j hj hab (hW2_le (hT_G ▸ h))
      hc_chordless := fun i j hj hab h => pre.hc_chordless i j hj hab (hW2_le (hT_G ▸ h))
      hd_chordless := fun i j hj hab h => pre.hd_chordless i j hj hab (hW2_le (hT_G ▸ h))
      hd_no_a1_chord := fun k hk h => pre.hd_no_a1_chord k hk (hW2_le (hT_G ▸ h))
      hd_adj := fun k hk => by
        rw [hT_G]
        by_cases hkz : k < x - 1
        · rcases (hsup.symm ▸ pre.hd_adj k hk : (W_top.G ⊔ W2.G).Adj _ _) with h1 | h2
          · exact (hd_not_Wtop k hkz (W_top.hsupp h1).1).elim
          · exact h2
        · -- `x - 1 ≤ k`: consecutive on `T_sub.outerCycle`!
          have h1 := T_sub.houter_adj ⟨d_path.length - 1 - k, by rw [hT_len, hW2_len]; omega⟩
          have hnext : cycNext T_sub.houter_len ⟨d_path.length - 1 - k, by rw [hT_len, hW2_len]; omega⟩ =
              ⟨d_path.length - k, by rw [hT_len, hW2_len]; omega⟩ := by
            apply Fin.ext; simp only [cycNext, hT_len, hW2_len]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hnext] at h1
          have hget : ∀ (m : ℕ) (hmz : x - 1 ≤ m) (hm : m < d_path.length),
              T_sub.outerCycle.get ⟨d_path.length - m, by rw [hT_len, hW2_len]; omega⟩ = d_path[m]'hm := fun m hmz hm => by
            simp only [List.get_eq_getElem]; simp_rw [houter]
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_dropLast, List.length_drop]; omega),
                List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_reverse, List.length_drop]; omega),
                List.getElem_append_right (by simp only [List.length_singleton]; omega),
                List.getElem_reverse, List.getElem_drop]
            congr 1; simp only [List.length_drop, List.length_singleton]; omega
          have ha' := hget (k + 1) (by omega) hk
          have hb' := hget k (by omega) (by omega)
          have hidx_eq : d_path.length - (k + 1) = d_path.length - 1 - k := by omega
          simp_rw [← hidx_eq] at h1
          rw [ha', hb', hT_G] at h1; exact h1.symm
      hd_int := fun k hk => by
        refine ⟨hT_V.symm ▸ hd_in_W2 k (by omega), fun hmem => ?_⟩
        rw [houter] at hmem
        simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hmem
        have hnot_out := (pre.hd_int k (by omega)).2
        rcases hmem with (((h1 | h2) | h3) | h4) | h5
        · exact hnot_out (by rw [h1, ← pre.get_idxA0]; exact List.get_mem _ _)
        · obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp h2
          simp only [List.length_drop, List.getElem_drop] at hm hm_eq
          have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp pre.hd_nodup)
            (hm_eq : d_path.get ⟨x - 1 + m, by omega⟩ = d_path.get ⟨k, by omega⟩))
          dsimp at hfin; omega
        · have hsub := List.dropLast_subset _ h3
          obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hsub
          simp only [List.length_drop, List.getElem_drop] at hm hm_eq
          exact hnot_out (by rw [← hm_eq, ← pre.get_idxA (w + m) (by omega) (by omega)]; exact List.get_mem _ _)
        · have hsub := List.dropLast_subset _ h4
          obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hsub
          exact hnot_out (by rw [← hm_eq, ← pre.get_idxB m hm]; exact List.get_mem _ _)
        · have hsub := List.dropLast_subset _ h5
          obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hsub
          exact hnot_out (by rw [← hm_eq, ← pre.get_idxC m hm]; exact List.get_mem _ _)
      hd0_b1 := by
        obtain ⟨tr, htr, htr_eq⟩ := hd0_face_W2
        rw [hT_G]; exact W2.innerFace_edges htr _ (by rw [htr_eq]; simp) _ (by rw [htr_eq]; simp)
          (T_cur.G.ne_of_adj pre.hd0_b1)
      hd0_b2 := by
        obtain ⟨tr, htr, htr_eq⟩ := hd0_face_W2
        rw [hT_G]; exact W2.innerFace_edges htr _ (by rw [htr_eq]; simp) _ (by rw [htr_eq]; simp)
          (T_cur.G.ne_of_adj pre.hd0_b2)
      hd0_face := hT_F.symm ▸ hd0_face_W2
      hprev_a_nbr := fun k hk => by
        obtain ⟨m, hm, hmy, hadj⟩ := pre.hprev_a_nbr k (by omega)
        have h2 : W2.G.Adj (d_path[k]'(by omega)) (a_path[m]'hm) := by
          rcases (hsup.symm ▸ hadj : (W_top.G ⊔ W2.G).Adj _ _) with h1 | h2
          · exact (hd_not_Wtop k hk (W_top.hsupp h1).1).elim
          · exact h2
        have hmw : w ≤ m := by
          by_contra hlt; push Not at hlt
          exact ha_mid_not_W2 m hmy hlt (W2.hsupp h2).2
        exact ⟨m, hm, hmw, hT_G.symm ▸ h2⟩ }

/-! ### Case 2.2.1 (`z = x` and `w = y + 1`) -/

/-- **Case 2.2.1 of Property 14**: `z = x` and `w = y + 1` (single triangle `(d_x, a_y, a_{y+1})`). -/
theorem prop14_case_221 (T_cur : WTriangulation V) {a_path b_path c_path d_path : List V} {x y : ℕ}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)
    (hy1_lt : y + 1 < a_path.length)
    (hadj : T_cur.G.Adj (d_path[x]'pre.hx) (a_path[y + 1]'hy1_lt))
    (ih14 : ∀ (T_sub : WTriangulation V) (a' b' c' d' : List V) (x' y' : ℕ)
      (pre' : Prop14Preconds T_sub a' b' c' d' x' y'), T_sub.numEdges < T_cur.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property14Inv T_sub a' b' c' d' x' y' pre' A B) :
    ∃ A B : SimpleGraph (StellVert V),
      Property14Inv T_cur a_path b_path c_path d_path x y pre A B := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len; have hd := pre.hd_pos
  have hx := pre.hx; have hy1 := pre.hy1; have hy := pre.hy; have ho := pre.outer_len
  let dx := d_path[x]'hx
  let ay := a_path[y]'hy
  let aw := a_path[y + 1]'hy1_lt
  let iu := pre.idxD x le_rfl hx
  let iv := pre.idxA (y + 1) (by omega) hy1_lt
  have hiu_get : T_cur.outerCycle.get iu = dx := pre.get_idxD x le_rfl hx
  have hiv_get : T_cur.outerCycle.get iv = aw := pre.get_idxA (y + 1) (by omega) hy1_lt
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at this; omega
  have hnot_adj : cycNext T_cur.houter_len iu ≠ iv ∧ cycNext T_cur.houter_len iv ≠ iu := by
    constructor <;> intro h <;> have hval := congrArg Fin.val h <;>
      simp only [cycNext, iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at hval
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hadj_uv : T_cur.G.Adj (T_cur.outerCycle.get iu) (T_cur.outerCycle.get iv) := by
    rw [hiu_get, hiv_get]; exact hadj
  obtain ⟨W_top, W2, hW1_outer, hW2_outer, _, hW2_le, hsup, _, hverts_union, hverts_inter,
    hfaces_disj, hfaces_union, _, hW2_lt⟩ :=
    T_cur.splitAlongChord iu iv hne hadj_uv hnot_adj.1 hnot_adj.2
  rw [hiu_get, hiv_get] at hverts_inter
  have hverts_inter' : W_top.verts ∩ W2.verts = {dx, aw} := by simpa using hverts_inter
  obtain ⟨T_sub, hT_V, hT_G, hT_F, hT_num, hT_len, hT_get⟩ :=
    exists_rotateOuter21 W2 ((a_path.length - 1 - (y + 1)) + (b_path.length - 1) + (c_path.length - 1))
  have pre' : Prop14Preconds T_sub a_path b_path c_path d_path x (y + 1) :=
    case22_preconds_same_x T_cur W_top W2 T_sub pre (by omega) hy1_lt hW1_outer hW2_outer
      hW2_le hsup hverts_inter' hfaces_union hT_V hT_G hT_F hT_len hT_get
  obtain ⟨A', B', h'⟩ := ih14 T_sub a_path b_path c_path d_path x (y + 1) pre' (hT_num.symm ▸ hW2_lt)
  have hd_uv : outerDist iu iv = 2 := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
    have h1 : 1 + (d_path.length - x) + (y + 1 - y) + T_cur.outerCycle.length - (d_path.length - x) =
        2 + T_cur.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_tri : W_top.outerCycle = [dx, ay, aw] := by
    rw [hW1_outer]
    apply List.ext_getElem
    · simp [T_cur.outerArc_length, hd_uv]
    · intro m hm1 _
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by simp [T_cur.outerArc_length, hd_uv] at hm1; omega
      rcases hm_cases with rfl | rfl | rfl
      · rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iu.val + 0) % T_cur.outerCycle.length = iu.val := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt iu.isLt]
        simp_rw [hmod]; exact hiu_get
      · rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iu.val + 1) % T_cur.outerCycle.length = (pre.idxA y le_rfl hy).val := by
          simp only [iu, Prop14Preconds.idxD, Prop14Preconds.idxA]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hmod]; exact pre.get_idxA y le_rfl hy
      · rw [T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iu.val + 2) % T_cur.outerCycle.length = iv.val := by
          simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hmod]; exact hiv_get
  have hdx_ay : T_cur.G.Adj dx ay := by
    have h := T_cur.houter_adj iu
    have hn : cycNext T_cur.houter_len iu = pre.idxA y le_rfl hy := by
      apply Fin.ext; simp only [cycNext, iu, Prop14Preconds.idxD, Prop14Preconds.idxA]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hn, hiu_get, pre.get_idxA] at h; exact h
  have hay_aw : T_cur.G.Adj ay aw := by
    have h := T_cur.houter_adj (pre.idxA y le_rfl hy)
    have hn : cycNext T_cur.houter_len (pre.idxA y le_rfl hy) = iv := by
      apply Fin.ext; simp only [cycNext, iv, Prop14Preconds.idxA]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hn, pre.get_idxA, hiv_get] at h; exact h
  have hdx_ne_ay : dx ≠ ay := T_cur.G.ne_of_adj hdx_ay
  have hay_ne_aw : ay ≠ aw := T_cur.G.ne_of_adj hay_aw
  have haw_ne_dx : aw ≠ dx := (T_cur.G.ne_of_adj hadj).symm
  let f : Tri V := mkTri hdx_ne_ay haw_ne_dx.symm hay_ne_aw
  have hf_eq : f.1 = {dx, ay, aw} := rfl
  have hf_T : f ∈ T_cur.innerFaces := T_cur.no_sep3_mem_innerFaces hdx_ay hay_aw hadj.symm (fun h => by
    have hcard := congrArg Finset.card h
    rw [List.toFinset_card_of_nodup T_cur.houter_nodup] at hcard
    have h3 : ({dx, ay, aw} : Finset V).card ≤ 3 := Finset.card_le_three
    omega)
  have hay_not_W2 : ay ∉ W2.verts := fun hay2 => by
    have hay1 : ay ∈ W_top.verts := W_top.outerCycle_subset_verts (by rw [hWtop_tri]; simp)
    have hmem : ay ∈ ({dx, aw} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨hay1, hay2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hdx_ne_ay h.symm
    · exact hay_ne_aw h
  have hf_Wtop : f ∈ W_top.innerFaces := by
    rw [← hfaces_union, Finset.mem_union] at hf_T
    rcases hf_T with h1 | h2
    · exact h1
    · exact (hay_not_W2 (W2.innerFace_subset_verts h2 (by rw [hf_eq]; simp))).elim
  obtain ⟨_, hWtop_verts, hWtop_faces, hWtop_G⟩ := W_top.K3_of_innerFace_eq_outer hWtop_tri hf_Wtop hf_eq
  let GA_pure : SimpleGraph (StellVert V) :=
    singleEdgeGraph (origVert dx) (origVert ay) ⊔ triangleCap (origVert dx) (origVert ay) (fVert f)
  let GA : SimpleGraph (StellVert V) := GA_pure ⊔ singleEdgeGraph (origVert aw) (origVert dx)
  let GB : SimpleGraph (StellVert V) :=
    singleEdgeGraph (origVert aw) (fVert f) ⊔ singleEdgeGraph (origVert ay) (origVert aw)
  have hext' : ExtendableStellation W2.G W2.verts W2.innerFaces A' B' := by
    rw [← hT_G, ← hT_V, ← hT_F]; exact h'.hext
  have hext_top : ExtendableStellation W_top.G W_top.verts W_top.innerFaces GA GB := by
    have htri := extendableStellation_singleTri hdx_ne_ay hay_ne_aw haw_ne_dx hf_eq false true
    dsimp only at htri
    simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq] at htri
    rw [← hWtop_verts, ← hWtop_faces, ← hWtop_G] at htri
    exact htri
  have hext : ExtendableStellation T_cur.G T_cur.verts T_cur.innerFaces (A' ⊔ GA) (B' ⊔ GB) := by
    apply hext'.of_union hext_top (by rw [sup_comm, hsup])
      (by rw [Finset.union_comm, hverts_union]) hfaces_disj.symm
      (by rw [Finset.union_comm, hfaces_union])
    intro u v h2uv h1uv
    have hu_in : u ∈ ({dx, aw} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨(W_top.hsupp h1uv).1, (W2.hsupp h2uv).1⟩
    have hv_in : v ∈ ({dx, aw} : Finset V) := hverts_inter' ▸ Finset.mem_inter.mpr ⟨(W_top.hsupp h1uv).2, (W2.hsupp h2uv).2⟩
    have hne_uv : u ≠ v := W_top.G.ne_of_adj h1uv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    have hA'_dxaw : A'.Adj (origVert dx) (origVert aw) := h'.hdx_ay_side.1
    have hGA_dxaw : GA.Adj (origVert dx) (origVert aw) :=
      Or.inr (singleEdgeGraph_self_adj (fun h => haw_ne_dx (Sum.inl.inj h))).symm
    rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
    · exact (hne_uv rfl).elim
    · exact ⟨fun _ => hGA_dxaw, fun _ => hA'_dxaw⟩
    · exact ⟨fun _ => hGA_dxaw.symm, fun _ => hA'_dxaw.symm⟩
    · exact (hne_uv rfl).elim
  -- `A' ⊔ GA = A' ⊔ GA_pure` (single `oneSum` at `{origVert dx}`!)
  have hA_simp : A' ⊔ GA = A' ⊔ GA_pure := by
    have hle : singleEdgeGraph (origVert aw) (origVert dx) ≤ A' := fun a b hab => by
      rcases hab.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h'.hdx_ay_side.1.symm
      · exact h'.hdx_ay_side.1
    calc A' ⊔ GA = (A' ⊔ singleEdgeGraph (origVert aw) (origVert dx)) ⊔ GA_pure := by simp only [GA]; ac_rfl
      _ = A' ⊔ GA_pure := by rw [sup_eq_left.mpr hle]
  let S' : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  let S_pure : Set (StellVert V) := {origVert dx, origVert ay, fVert f}
  have hdx_S' : origVert dx ∈ S' := (hext'.hsuppA h'.hdx_ay_side.1).1
  have haw_S' : origVert aw ∈ S' := (hext'.hsuppA h'.hdx_ay_side.1).2
  have hay_not_S' : origVert ay ∉ S' := fun h => by
    simp only [S', Finset.mem_coe, origVert_mem_stellVerts] at h; exact hay_not_W2 h
  have hf_not_S' : fVert f ∉ S' := fun h => by
    simp only [S', Finset.mem_coe, fVert_mem_stellVerts] at h
    exact Finset.disjoint_left.mp hfaces_disj hf_Wtop h
  have hS'_inter_pure : S' ∩ S_pure = {origVert dx} := by
    ext z; simp only [S_pure, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl⟩; rfl; exact (hay_not_S' hz).elim; exact (hf_not_S' hz).elim
    · rintro rfl; exact ⟨hdx_S', Or.inl rfl⟩
  have hS'_union_pure : S' ∪ S_pure = (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
    have hS_top_eq : (stellVerts W_top.verts W_top.innerFaces : Set (StellVert V)) =
        {origVert dx, origVert ay, origVert aw, fVert f} := by
      simp only [hWtop_verts, hWtop_faces]; ext z; cases z <;> simp [stellVerts]
    have hU : S' ∪ (stellVerts W_top.verts W_top.innerFaces : Set (StellVert V)) =
        (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
      rw [← Finset.coe_union, stellVerts_union, Finset.union_comm W2.verts, hverts_union,
          Finset.union_comm W2.innerFaces, hfaces_union]
    rw [← hU, hS_top_eq]
    ext z; simp only [S_pure, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | rfl | rfl | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (h | rfl | rfl | rfl | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl haw_S'
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hdx_ne_ay' : origVert dx ≠ origVert ay := fun h => hdx_ne_ay (Sum.inl.inj h)
  have h0_br := singleEdge_isCOGBridge hdx_ne_ay'
  have hsupp0_pure : SupportedOn (singleEdgeGraph (origVert dx) (origVert ay)) {origVert dx, origVert ay} :=
    singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl)
  have hg_pure := (singleEdge_isCOG hdx_ne_ay').attachTriangle_cap hsupp0_pure h0_br.isSide (w := fVert f) (by simp)
  have hGA_pure_supp : SupportedOn GA_pure S_pure := fun x y h => by
    rcases h with h | h
    · exact singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr (Or.inl rfl)) h
    · exact triangleCap_supportedOn (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h
  have hGA_pure_conn : ConnectedOn GA_pure S_pure := by
    refine ⟨⟨origVert dx, Or.inl rfl⟩, fun a ha b hb => ?_⟩
    have hr : ∀ z ∈ S_pure, GA_pure.Reachable (origVert dx) z := by
      rintro z (rfl | rfl | rfl)
      · exact Reachable.rfl
      · exact SimpleGraph.Adj.reachable (show GA_pure.Adj _ _ from Or.inl (singleEdgeGraph_self_adj hdx_ne_ay'))
      · exact SimpleGraph.Adj.reachable (show GA_pure.Adj _ _ from Or.inr (Or.inl (singleEdgeGraph_self_adj Sum.inl_ne_inr)))
    exact (hr a ha).symm.trans (hr b hb)
  have hA_cog : IsCOG (A' ⊔ GA) := by
    rw [hA_simp]; exact h'.hA_cog.oneSum hg_pure.1 hext'.hsuppA hGA_pure_supp hS'_inter_pure.subset
  have hA_conn : ConnectedOn (A' ⊔ GA) (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
    rw [hA_simp, ← hS'_union_pure]
    have h0 := h'.hA_conn; rw [hT_V, hT_F] at h0
    exact ConnectedOn.of_sup_overlap h0 hGA_pure_conn hdx_S' (Or.inl rfl)
  -- For `B = B' ⊔ GB`: two `attachPendantEdge`s at `origVert aw ∈ S'`!
  have hB_regroup : B' ⊔ GB = (B' ⊔ singleEdgeGraph (origVert aw) (origVert ay)) ⊔
      singleEdgeGraph (origVert aw) (fVert f) := by
    simp only [GB]; rw [singleEdgeGraph_comm (origVert ay) (origVert aw)]; ac_rfl
  have hB1 := h'.hB_cog.attachPendantEdge hext'.hsuppB haw_S' hay_not_S'
  have hB1_supp : SupportedOn (B' ⊔ singleEdgeGraph (origVert aw) (origVert ay)) (S' ∪ {origVert ay}) := fun a b h => by
    rcases h with h | h
    · exact ⟨Or.inl (hext'.hsuppB h).1, Or.inl (hext'.hsuppB h).2⟩
    · exact singleEdgeGraph_supportedOn (Or.inl haw_S') (Or.inr rfl) h
  have hf_not_S1 : fVert f ∉ S' ∪ {origVert ay} := by
    rintro (h | h); exact hf_not_S' h; exact Sum.inr_ne_inl h
  have hB2 := hB1.1.attachPendantEdge hB1_supp (Or.inl haw_S') hf_not_S1
  have hB_2comp : HasTwoCompsSep (B' ⊔ GB) (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V))
      (origVert (b_path[0]'(by omega))) (origVert (b_path[b_path.length - 1]'(by omega))) := by
    rw [hB_regroup]
    have h0 := h'.hB_2comp; rw [hT_V, hT_F] at h0
    have hU1 : S' ∪ {origVert ay} = S' ∪ {origVert aw, origVert ay} := by
      ext z; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      exact ⟨by rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr rfl),
             by rintro (h | rfl | rfl); exact Or.inl h; exact Or.inl haw_S'; exact Or.inr rfl⟩
    have hI1 : S' ∩ {origVert aw, origVert ay} = {origVert aw} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨hz, rfl | rfl⟩; rfl; exact (hay_not_S' hz).elim, by rintro rfl; exact ⟨haw_S', Or.inl rfl⟩⟩
    have h2c1 : HasTwoCompsSep (B' ⊔ singleEdgeGraph (origVert aw) (origVert ay)) (S' ∪ {origVert ay})
        (origVert (b_path[0]'(by omega))) (origVert (b_path[b_path.length - 1]'(by omega))) := by
      rw [hU1]
      exact h0.oneSum_left hext'.hsuppB (singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl))
        hI1 (singleEdge_connectedOn (fun h => hay_ne_aw (Sum.inl.inj h).symm))
    have hU2 : (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) =
        (S' ∪ {origVert ay}) ∪ {origVert aw, fVert f} := by
      rw [← hS'_union_pure]
      ext z; simp only [S_pure, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | rfl | rfl | rfl)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inl hdx_S')
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro ((h | rfl) | (rfl | rfl))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl haw_S'
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hI2 : (S' ∪ {origVert ay}) ∩ {origVert aw, fVert f} = {origVert aw} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨hz, rfl | rfl⟩; rfl; exact (hf_not_S1 hz).elim,
             by rintro rfl; exact ⟨Or.inl haw_S', Or.inl rfl⟩⟩
    rw [hU2]
    exact h2c1.oneSum_left hB1_supp (singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl))
      hI2 (singleEdge_connectedOn Sum.inl_ne_inr)
  refine ⟨A' ⊔ GA, B' ⊔ GB, ⟨hext, hA_cog, hB_regroup.symm ▸ hB2.1, hA_conn, hB_2comp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hA_simp]; exact h'.ha1_ds_bridge.oneSum_left hext'.hsuppA hGA_pure_supp hS'_inter_pure
  · intro i hi hix; rw [hA_simp]; exact (h'.hd_bridges i hi hix).oneSum_left hext'.hsuppA hGA_pure_supp hS'_inter_pure
  · rw [hA_simp]; exact (hg_pure.2.2.2.2.2 h0_br).oneSum_right hext'.hsuppA hGA_pure_supp hS'_inter_pure
  · intro i hi hiy; rw [hB_regroup]
    by_cases hiy_eq : i = y
    · subst hiy_eq; exact hB2.2.2.2 _ _ hB1.2.1.symm
    · exact hB2.2.2.2 _ _ (hB1.2.2.2 _ _ (h'.ha_bridges i hi (by omega)))
  · intro j hj; rw [hA_simp]; exact (h'.hb_bridges j hj).oneSum_left hext'.hsuppA hGA_pure_supp hS'_inter_pure
  · intro k hk; rw [hB_regroup]; exact hB2.2.2.2 _ _ (hB1.2.2.2 _ _ (h'.hc_bridges k hk))

/-! ### Case 2.2.2 (`z = x - 1` and `w = y`) -/

/-- **Case 2.2.2 of Property 14**: `0 < x`, `z = x - 1`, and `w = y` (single triangle `(d_x, a_y, d_{x-1})`). -/
theorem prop14_case_222 (T_cur : WTriangulation V) {a_path b_path c_path d_path : List V} {x y : ℕ}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y)
    (hx_pos : 0 < x)
    (hadj : T_cur.G.Adj (d_path[x - 1]'(by have := pre.hx; omega)) (a_path[y]'pre.hy))
    (ih14 : ∀ (T_sub : WTriangulation V) (a' b' c' d' : List V) (x' y' : ℕ)
      (pre' : Prop14Preconds T_sub a' b' c' d' x' y'), T_sub.numEdges < T_cur.numEdges →
      ∃ A B : SimpleGraph (StellVert V), Property14Inv T_sub a' b' c' d' x' y' pre' A B) :
    ∃ A B : SimpleGraph (StellVert V),
      Property14Inv T_cur a_path b_path c_path d_path x y pre A B := by
  have ha := pre.ha_len; have hb := pre.hb_len; have hc := pre.hc_len; have hd := pre.hd_pos
  have hx := pre.hx; have hy1 := pre.hy1; have hy := pre.hy; have ho := pre.outer_len
  let dx := d_path[x]'hx
  let dz := d_path[x - 1]'(by omega)
  let ay := a_path[y]'hy
  let iu := pre.idxD x le_rfl hx
  let iv := pre.idxA y le_rfl hy
  have hiu_get : T_cur.outerCycle.get iu = dx := pre.get_idxD x le_rfl hx
  have hiv_get : T_cur.outerCycle.get iv = ay := pre.get_idxA y le_rfl hy
  have hne : iu ≠ iv := fun h => by
    have := congrArg Fin.val h; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA] at this; omega
  have hdx_ay : T_cur.G.Adj dx ay := by
    have h := T_cur.houter_adj iu
    have hn : cycNext T_cur.houter_len iu = iv := by
      apply Fin.ext; simp only [cycNext, iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hn, hiu_get, hiv_get] at h; exact h
  have hdz_dx : T_cur.G.Adj dz dx := by
    have := pre.hd_adj (x - 1) (by omega)
    simp_rw [show x - 1 + 1 = x by omega] at this; exact this
  have hdx_ne_ay : dx ≠ ay := T_cur.G.ne_of_adj hdx_ay
  have hdz_ne_dx : dz ≠ dx := T_cur.G.ne_of_adj hdz_dx
  have hdz_ne_ay : dz ≠ ay := T_cur.G.ne_of_adj hadj
  have hdz_not_out : dz ∉ T_cur.outerCycle := (pre.hd_int (x - 1) (by omega)).2
  let P : List V := [dx, dz, ay]
  have hP_nodup : P.Nodup := by simp [P, hdz_ne_dx.symm, hdx_ne_ay, hdz_ne_ay]
  have hP_adj : ∀ (k : ℕ) (hk : k + 1 < P.length), T_cur.G.Adj (P[k]'(by omega)) (P[k + 1]'hk) := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by simp [P] at hk; omega
    rcases hk_cases with rfl | rfl
    · exact hdz_dx.symm
    · exact hadj
  obtain ⟨W_top, W2, hW1_outer, hW2_outer, _, hW2_le, hsup, hinf, hverts_union, hverts_inter,
    hfaces_disj, hfaces_union, _, hW2_lt⟩ :=
    T_cur.splitAlongPath iu iv hne P (by simp [P]) hP_nodup hiu_get.symm hiv_get.symm hP_adj
      (fun k hk hk0 hk1 => by
        have hk_eq : k = 1 := by simp [P] at hk hk1; omega
        subst hk_eq; exact hdz_not_out)
      (fun h => by simp [P] at h)
  have hPint_eq : pathInterior P = [dz] := rfl
  simp only [hPint_eq, List.reverse_singleton] at hW1_outer hW2_outer
  obtain ⟨T_sub, hT_V, hT_G, hT_F, hT_num, hT_len, hT_get⟩ :=
    exists_rotateOuter21 W2 ((a_path.length - 1 - y) + (b_path.length - 1) + (c_path.length - 1))
  have pre' : Prop14Preconds T_sub a_path b_path c_path d_path (x - 1) y :=
    case22_preconds_prev_x T_cur W_top W2 T_sub pre hx_pos le_rfl hy hW1_outer hW2_outer
      hW2_le hsup hverts_inter hfaces_union hT_V hT_G hT_F hT_len hT_get
  obtain ⟨A', B', h'⟩ := ih14 T_sub a_path b_path c_path d_path (x - 1) y pre' (hT_num.symm ▸ hW2_lt)
  have hd_uv : outerDist iu iv = 1 := by
    unfold outerDist; simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
    have h1 : 1 + (d_path.length - x) + (y - y) + T_cur.outerCycle.length - (d_path.length - x) =
        1 + T_cur.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hWtop_tri : W_top.outerCycle = [dx, ay, dz] := by
    rw [hW1_outer]
    apply List.ext_getElem
    · simp [T_cur.outerArc_length, hd_uv]
    · intro m hm1 _
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by simp [T_cur.outerArc_length, hd_uv] at hm1; omega
      rcases hm_cases with rfl | rfl | rfl
      · rw [List.getElem_append_left (by rw [T_cur.outerArc_length, hd_uv]; omega), T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iu.val + 0) % T_cur.outerCycle.length = iu.val := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt iu.isLt]
        simp_rw [hmod]; exact hiu_get
      · rw [List.getElem_append_left (by rw [T_cur.outerArc_length, hd_uv]; omega), T_cur.outerArc_getElem, List.get_eq_getElem]
        have hmod : (iu.val + 1) % T_cur.outerCycle.length = iv.val := by
          simp only [iu, iv, Prop14Preconds.idxD, Prop14Preconds.idxA]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp_rw [hmod]; exact hiv_get
      · rw [List.getElem_append_right (by rw [T_cur.outerArc_length, hd_uv])]
        simp [T_cur.outerArc_length, hd_uv, dz]
  let f : Tri V := mkTri hdx_ne_ay hdz_ne_dx.symm hdz_ne_ay.symm
  have hf_eq : f.1 = {dx, ay, dz} := rfl
  have hf_T : f ∈ T_cur.innerFaces := T_cur.no_sep3_mem_innerFaces hdx_ay hadj.symm hdz_dx (fun h => by
    have : dz ∈ T_cur.outerCycle.toFinset := h ▸ (by simp : dz ∈ ({dx, ay, dz} : Finset V))
    exact hdz_not_out (List.mem_toFinset.mp this))
  have hf_Wtop : f ∈ W_top.innerFaces := by
    rw [← hfaces_union, Finset.mem_union] at hf_T
    rcases hf_T with h1 | h2
    · exact h1
    · exfalso
      have hW2_dxay : W2.G.Adj dx ay := W2.innerFace_edges h2 dx (by rw [hf_eq]; simp) ay (by rw [hf_eq]; simp) hdx_ne_ay
      have hW1_dxay : W_top.G.Adj dx ay := by
        have hlen3 : W_top.outerCycle.length = 3 := by rw [hWtop_tri]; rfl
        have := W_top.houter_adj ⟨0, by omega⟩
        have hn : cycNext W_top.houter_len ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [cycNext, hlen3])
        rw [hn] at this; simpa [List.get_eq_getElem, hWtop_tri] using this
      have hinf_dxay : (pathGraph P).Adj dx ay := hinf ▸ ⟨hW1_dxay, hW2_dxay⟩
      rw [pathGraph_adj_iff hP_nodup] at hinf_dxay
      rcases hinf_dxay with ⟨k, hk, heq⟩
      have hk_cases : k = 0 ∨ k = 1 := by simp [P] at hk; omega
      rcases hk_cases with rfl | rfl
      · simp only [P] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hdz_ne_ay h.symm
        · exact hdz_ne_dx h.symm
      · simp only [P] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact hdz_ne_dx h.symm
        · exact hdz_ne_ay h.symm
  obtain ⟨_, hWtop_verts, hWtop_faces, hWtop_G⟩ := W_top.K3_of_innerFace_eq_outer hWtop_tri hf_Wtop hf_eq
  have hf_eq' : f.1 = {dx, dz, ay} := by
    rw [hf_eq]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  let GA : SimpleGraph (StellVert V) :=
    singleEdgeGraph (origVert dz) (origVert ay) ⊔
    triangleCap (origVert dz) (origVert ay) (origVert dx) ⊔
    triangleCap (origVert dx) (origVert dz) (fVert f)
  let GB : SimpleGraph (StellVert V) := singleEdgeGraph (origVert ay) (fVert f)
  have hGA_eq_tri : GA = singleEdgeGraph (origVert dx) (origVert dz) ⊔
      triangleCap (origVert dx) (origVert dz) (fVert f) ⊔
      singleEdgeGraph (origVert dz) (origVert ay) ⊔
      singleEdgeGraph (origVert ay) (origVert dx) := by
    simp only [GA, triangleCap]
    rw [singleEdgeGraph_comm (origVert dx) (origVert dz), singleEdgeGraph_comm (origVert ay) (origVert dx)]
    ac_rfl
  have hext' : ExtendableStellation W2.G W2.verts W2.innerFaces A' B' := by
    rw [← hT_G, ← hT_V, ← hT_F]; exact h'.hext
  have hext_top : ExtendableStellation W_top.G W_top.verts W_top.innerFaces GA GB := by
    have htri := extendableStellation_singleTri hdz_ne_dx.symm hdz_ne_ay hdx_ne_ay.symm hf_eq' true true
    dsimp only at htri
    simp only [↓reduceIte, sup_bot_eq] at htri
    have hV_eq : ({dx, dz, ay} : Finset V) = W_top.verts := by
      rw [hWtop_verts]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    have hG_eq : singleEdgeGraph dx dz ⊔ singleEdgeGraph dz ay ⊔ singleEdgeGraph ay dx = W_top.G := by
      rw [hWtop_G, singleEdgeGraph_comm dx dz, singleEdgeGraph_comm dz ay, singleEdgeGraph_comm ay dx]
      ac_rfl
    rw [hV_eq, hG_eq, ← hWtop_faces, ← hGA_eq_tri] at htri
    exact htri
  have hdz_ne_ay' : origVert dz ≠ origVert ay := fun h => hdz_ne_ay (Sum.inl.inj h)
  have hdx_ne_dz' : origVert dx ≠ origVert dz := fun h => hdz_ne_dx (Sum.inl.inj h).symm
  have hA'_dxdz_br : IsCOGBridge A' (origVert dx) (origVert dz) := by
    have hbr := h'.hd_bridges (x - 1) (by omega) le_rfl
    simp_rw [show x - 1 + 1 = x by omega] at hbr
    exact hbr.symm
  have hext : ExtendableStellation T_cur.G T_cur.verts T_cur.innerFaces (A' ⊔ GA) (B' ⊔ GB) := by
    apply hext'.of_union hext_top (by rw [sup_comm, hsup])
      (by rw [Finset.union_comm, hverts_union]) hfaces_disj.symm
      (by rw [Finset.union_comm, hfaces_union])
    intro u v h2uv h1uv
    have hinf' : (pathGraph P).Adj u v := hinf ▸ ⟨h1uv, h2uv⟩
    rw [pathGraph_adj_iff hP_nodup] at hinf'
    rcases hinf' with ⟨k, hk, heq⟩
    have hk_cases : k = 0 ∨ k = 1 := by simp [P] at hk; omega
    have hA'_dxdz : A'.Adj (origVert dx) (origVert dz) := hA'_dxdz_br.1
    have hA'_dzay : A'.Adj (origVert dz) (origVert ay) := h'.hdx_ay_side.1
    have hGA_dxdz : GA.Adj (origVert dx) (origVert dz) :=
      Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj hdx_ne_dz'.symm).symm))
    have hGA_dzay : GA.Adj (origVert dz) (origVert ay) :=
      Or.inl (Or.inl (singleEdgeGraph_self_adj hdz_ne_ay'))
    rcases hk_cases with rfl | rfl
    · simp only [P] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => hGA_dxdz, fun _ => hA'_dxdz⟩
      · exact ⟨fun _ => hGA_dxdz.symm, fun _ => hA'_dxdz.symm⟩
    · simp only [P] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => hGA_dzay, fun _ => hA'_dzay⟩
      · exact ⟨fun _ => hGA_dzay.symm, fun _ => hA'_dzay.symm⟩
  let S' : Set (StellVert V) := (stellVerts W2.verts W2.innerFaces : Set (StellVert V))
  let S_top : Set (StellVert V) := (stellVerts W_top.verts W_top.innerFaces : Set (StellVert V))
  have hS_top_eq : S_top = {origVert dx, origVert ay, origVert dz, fVert f} := by
    simp only [S_top, hWtop_verts, hWtop_faces]; ext z; cases z <;> simp [stellVerts]
  have h0_br := singleEdge_isCOGBridge hdz_ne_ay'
  have hdx_not0 : origVert dx ∉ ({origVert dz, origVert ay} : Set (StellVert V)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
    rintro (h | h); exact hdz_ne_dx h.symm; exact hdx_ne_ay h
  have hg1 := (singleEdge_isCOG hdz_ne_ay').attachTriangle_cap
    (singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl)) h0_br.isSide hdx_not0
  have hsupp1 : SupportedOn (singleEdgeGraph (origVert dz) (origVert ay) ⊔
      triangleCap (origVert dz) (origVert ay) (origVert dx))
      {origVert dx, origVert ay, origVert dz} := fun a b h => by
    rcases h with h | h
    · exact singleEdgeGraph_supportedOn (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) h
    · exact triangleCap_supportedOn (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) h
  have hg2 := hg1.1.attachTriangle_cap hsupp1 hg1.2.1.symm (w := fVert f) (by simp)
  have hGA_conn : ConnectedOn GA S_top := by
    rw [hS_top_eq]
    have h1a : GA.Adj (origVert dz) (origVert ay) := Or.inl (Or.inl (singleEdgeGraph_self_adj hdz_ne_ay'))
    have h1b : GA.Adj (origVert dz) (origVert dx) := Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj hdx_ne_dz'.symm)))
    have h1f : GA.Adj (origVert dz) (fVert f) := Or.inr (Or.inr (singleEdgeGraph_self_adj Sum.inl_ne_inr))
    refine ⟨⟨origVert dz, Or.inr (Or.inr (Or.inl rfl))⟩, fun a ha b hb => ?_⟩
    have hr : ∀ z ∈ ({origVert dx, origVert ay, origVert dz, fVert f} : Set (StellVert V)),
        GA.Reachable (origVert dz) z := by
      rintro z (rfl | rfl | rfl | rfl)
      · exact h1b.reachable
      · exact h1a.reachable
      · exact Reachable.rfl
      · exact h1f.reachable
    exact (hr a ha).symm.trans (hr b hb)
  have hGA_side_dzay : IsSide GA (origVert dz) (origVert ay) := by
    apply hg2.2.2.2.1 _ _ (hg1.2.2.2.2.2 h0_br)
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hdx_ne_dz' h.symm
    · exact hdx_ne_ay (Sum.inl.inj h).symm
  have hGA_side_dxay : IsSide GA (origVert dx) (origVert ay) := by
    apply hg2.2.2.2.1 _ _ hg1.2.2.1.symm
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hdz_ne_ay (Sum.inl.inj h).symm
    · exact hdx_ne_dz' h
  have hS_union : S' ∪ S_top = (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
    rw [← Finset.coe_union, stellVerts_union, Finset.union_comm W2.verts, hverts_union,
        Finset.union_comm W2.innerFaces, hfaces_union]
  have hS_inter : S' ∩ S_top = {origVert dx, origVert dz, origVert ay} := by
    rw [← Finset.coe_inter, stellVerts_inter_of_disj_faces hfaces_disj.symm,
        Finset.inter_comm W2.verts, hverts_inter]
    ext z; cases z <;> simp [P, dx, dz, ay]
  have hA'_conn : ConnectedOn A' S' := by have h0 := h'.hA_conn; rw [hT_V, hT_F] at h0; exact h0
  have hB'_2c : HasTwoCompsSep B' S' (origVert (b_path[0]'(by omega)))
      (origVert (b_path[b_path.length - 1]'(by omega))) := by
    have h0 := h'.hB_2comp; rw [hT_V, hT_F] at h0; exact h0
  have hA_glue := h'.hA_cog.glue_bridge_side_fan hg2.1 hext'.hsuppA hext_top.hsuppA
    hA'_conn hGA_conn hS_inter hA'_dxdz_br h'.hdx_ay_side
    (Or.inl (Or.inr (Or.inl (singleEdgeGraph_self_adj hdx_ne_dz'.symm).symm)))
    hGA_side_dzay (fun h => hdx_ne_ay (Sum.inl.inj h).symm)
  have hay_S' : origVert ay ∈ S' := (hS_inter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1
  have hf_not_S' : fVert f ∉ S' := fun hf' => by
    simp only [S', Finset.mem_coe, fVert_mem_stellVerts] at hf'
    exact Finset.disjoint_left.mp hfaces_disj hf_Wtop hf'
  have hB_pen := h'.hB_cog.attachPendantEdge hext'.hsuppB hay_S' hf_not_S'
  have hS_union_B : S' ∪ {origVert ay, fVert f} = (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V)) := by
    rw [← hS_union, hS_top_eq]
    have hdx_S' : origVert dx ∈ S' := (hS_inter.symm ▸ Set.mem_insert _ _).1
    have hdz_S' : origVert dz ∈ S' := (hS_inter.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)).1
    ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (h | rfl | rfl); exact Or.inl h; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inr rfl))),
           by rintro (h | rfl | rfl | rfl | rfl); exact Or.inl h; exact Or.inl hdx_S'; exact Or.inr (Or.inl rfl); exact Or.inl hdz_S'; exact Or.inr (Or.inr rfl)⟩
  have hS_inter_B : S' ∩ {origVert ay, fVert f} = {origVert ay} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨hz, rfl | rfl⟩; rfl; exact (hf_not_S' hz).elim, by rintro rfl; exact ⟨hay_S', Or.inl rfl⟩⟩
  have hB_2comp : HasTwoCompsSep (B' ⊔ GB) (stellVerts T_cur.verts T_cur.innerFaces : Set (StellVert V))
      (origVert (b_path[0]'(by omega))) (origVert (b_path[b_path.length - 1]'(by omega))) := by
    rw [← hS_union_B]
    exact hB'_2c.oneSum_left hext'.hsuppB (singleEdgeGraph_supportedOn (Or.inl rfl) (Or.inr rfl))
      hS_inter_B (singleEdge_connectedOn Sum.inl_ne_inr)
  -- Helper: any edge `(u, v)` with both endpoints in `T_cur.outerCycle` is disjoint from `{d_{x-1}, _}`!
  have hbr_of_out : ∀ {u v : V}, u ∈ T_cur.outerCycle → v ∈ T_cur.outerCycle →
      IsCOGBridge A' (origVert u) (origVert v) → IsCOGBridge (A' ⊔ GA) (origVert u) (origVert v) := by
    intro u v hu hv hbr
    apply hA_glue.2.2.2.2.1 _ _ hbr
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hdz_not_out (by rw [← Sum.inl.inj h]; exact hv)
      · exact hdz_not_out (by rw [← Sum.inl.inj h]; exact hu)
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdz_not_out (by rw [← Sum.inl.inj h]; exact hu)
      · exact hdz_not_out (by rw [← Sum.inl.inj h]; exact hv)
  refine ⟨A' ⊔ GA, B' ⊔ GB, ⟨hext, hA_glue.1, hB_pen.1, hS_union ▸ hA_glue.2.1, hB_2comp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hbr_of_out (by rw [← pre.get_idxA0]; exact List.get_mem _ _)
      (by rw [← pre.get_idxD (d_path.length - 1) (by omega) (by omega)]; exact List.get_mem _ _)
      h'.ha1_ds_bridge
  · intro i hi hix
    exact hbr_of_out (by rw [← pre.get_idxD i hix (by omega)]; exact List.get_mem _ _)
      (by rw [← pre.get_idxD (i + 1) (by omega) hi]; exact List.get_mem _ _)
      (h'.hd_bridges i hi (by omega))
  · apply hA_glue.2.2.1 _ _ hGA_side_dxay
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
    · exact hdx_ne_dz' h1'
    · exact hdx_ne_ay (Sum.inl.inj h1')
  · intro i hi hiy; exact hB_pen.2.2.2 _ _ (h'.ha_bridges i hi hiy)
  · intro j hj
    exact hbr_of_out (by rw [← pre.get_idxB j (by omega)]; exact List.get_mem _ _)
      (by rw [← pre.get_idxB (j + 1) hj]; exact List.get_mem _ _)
      (h'.hb_bridges j hj)
  · intro k hk; exact hB_pen.2.2.2 _ _ (h'.hc_bridges k hk)

end

end OuterplanarPartition
