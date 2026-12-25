import OuterplanarPartition.Prop13Cases
import OuterplanarPartition.Prop13Case14
import OuterplanarPartition.Prop14Case21
import OuterplanarPartition.Prop14Case22

/-!
# Gonçalves's Properties 13 and 14 (Mutual Strong Induction)

This module combines all 11 cases (`Base_K3`, `Case_1.1`, `Case_1.2`, `Case_1.3`,
`Case_1.4.1`, `Case_1.4.2`, `Case_2.1`, `Case_2.2.1`, `Case_2.2.2`, `Case_2.2.3`,
`Case_2.2.4`) by mutual strong induction on `W.numEdges` to prove:
- `property_13`: Every `WTriangulation` with a chordless 3-boundary `(a_path, b_path, c_path)`
  admits an extendable stellation `(A, B)` satisfying `Property13Inv`.
- `property_14`: Every `WTriangulation` satisfying `Prop14Preconds` at `(x, y)` admits an
  extendable stellation `(A, B)` satisfying `Property14Inv`.
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Mutual strong induction on the edge bound `n` proving both Property 13 and Property 14. -/
theorem property_13_and_14 (n : ℕ) :
    (∀ (W : WTriangulation V) (a_path b_path c_path : List V)
      (tb : IsThreeBoundary W a_path b_path c_path), W.numEdges ≤ n →
      ∃ A B : SimpleGraph (StellVert V), Property13Inv W a_path b_path c_path tb A B) ∧
    (∀ (T_cur : WTriangulation V) (a_path b_path c_path d_path : List V) (x y : ℕ)
      (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y), T_cur.numEdges ≤ n →
      ∃ A B : SimpleGraph (StellVert V),
        Property14Inv T_cur a_path b_path c_path d_path x y pre A B) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · -- Property 13
      intro W a_path b_path c_path tb hle
      have ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
          (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < W.numEdges →
          ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B :=
        fun W' a' b' c' tb' hlt => (ih W'.numEdges (by omega)).1 W' a' b' c' tb' le_rfl
      have ih14 : ∀ (T_cur : WTriangulation V) (a' b' c' d' : List V) (x' y' : ℕ)
          (pre' : Prop14Preconds T_cur a' b' c' d' x' y'), T_cur.numEdges < W.numEdges →
          ∃ A B : SimpleGraph (StellVert V),
            Property14Inv T_cur a' b' c' d' x' y' pre' A B :=
        fun T_cur a' b' c' d' x' y' pre' hlt =>
          (ih T_cur.numEdges (by omega)).2 T_cur a' b' c' d' x' y' pre' le_rfl
      by_cases hle3 : W.numEdges ≤ 3
      · exact prop13_base_K3 W tb (le_antisymm hle3 W.three_le_numEdges)
      · have hm : 3 < W.numEdges := by omega
        -- Case 1.1: chord `a_1 b_j` with `1 ≤ j < q - 1`
        by_cases h11 : ∃ (j : ℕ) (hj : j + 1 < b_path.length), 0 < j ∧
            W.G.Adj (a_path[0]'(by have := tb.ha_len; omega)) (b_path[j]'(by omega))
        · rcases h11 with ⟨j, hj, hj0, hadj⟩
          exact prop13_case_11 W tb j hj0 hj hadj ih13
        · have hno11 : ∀ (j : ℕ) (hj : j + 1 < b_path.length), 0 < j →
              ¬ W.G.Adj (a_path[0]'(by have := tb.ha_len; omega)) (b_path[j]'(by omega)) :=
            fun j hj hj0 hadj => h11 ⟨j, hj, hj0, hadj⟩
          -- Case 1.2: chord `a_i b_j` with `1 ≤ i < p - 1`, `1 ≤ j < q` (maximize `j`)
          by_cases h12 : ∃ (i j : ℕ) (hi : i + 1 < a_path.length) (hj : j < b_path.length),
              0 < i ∧ 0 < j ∧ W.G.Adj (a_path[i]'(by omega)) (b_path[j]'hj)
          · let Js : Finset ℕ := (Finset.range b_path.length).filter (fun j =>
              0 < j ∧ ∃ (i : ℕ) (hi : i + 1 < a_path.length) (hj : j < b_path.length),
                0 < i ∧ W.G.Adj (a_path[i]'(by omega)) (b_path[j]'hj))
            have hJs_ne : Js.Nonempty := by
              rcases h12 with ⟨i, j, hi, hj, hi0, hj0, hadj⟩
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj0, i, hi, hj, hi0, hadj⟩⟩
            let j := Js.max' hJs_ne
            have hj_mem := Finset.mem_filter.mp (Finset.max'_mem Js hJs_ne)
            rcases hj_mem.2 with ⟨hj0, i, hi, hj, hi0, hadj⟩
            have hmax : ∀ (i' j' : ℕ) (_hi1' : 1 ≤ i') (_hi' : i' + 1 < a_path.length)
                (_hj_gt : j < j') (hj' : j' < b_path.length),
                ¬ W.G.Adj (a_path[i']'(by omega)) (b_path[j']'hj') := by
              intro i' j' hi1' hi' hj_gt hj' hadj'
              have hj'_mem : j' ∈ Js := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hj', by omega, i', hi', hj', hi1', hadj'⟩
              have hle' : j' ≤ j := Finset.le_max' Js j' hj'_mem
              omega
            exact prop13_case_12 W tb i j hi0 hi hj0 hj hadj hmax ih13
          · have hno12 : ∀ (i j : ℕ) (hi : i + 1 < a_path.length) (hj : j < b_path.length),
                0 < i → 0 < j → ¬ W.G.Adj (a_path[i]'(by omega)) (b_path[j]'hj) :=
              fun i j hi hj hi0 hj0 hadj => h12 ⟨i, j, hi, hj, hi0, hj0, hadj⟩
            -- Case 1.3: chord `a_i c_j` with `1 ≤ i < p`, `1 ≤ j < r - 1` (maximize `i`)
            by_cases h13 : ∃ (i j : ℕ) (hi : i < a_path.length) (hj : j + 1 < c_path.length),
                0 < i ∧ 0 < j ∧ W.G.Adj (a_path[i]'hi) (c_path[j]'(by omega))
            · let Is : Finset ℕ := (Finset.range a_path.length).filter (fun i =>
                0 < i ∧ ∃ (j : ℕ) (hi : i < a_path.length) (hj : j + 1 < c_path.length),
                  0 < j ∧ W.G.Adj (a_path[i]'hi) (c_path[j]'(by omega)))
              have hIs_ne : Is.Nonempty := by
                rcases h13 with ⟨i, j, hi, hj, hi0, hj0, hadj⟩
                exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi0, j, hi, hj, hj0, hadj⟩⟩
              let i := Is.max' hIs_ne
              have hi_mem := Finset.mem_filter.mp (Finset.max'_mem Is hIs_ne)
              rcases hi_mem.2 with ⟨hi0, j, hi, hj, hj0, hadj⟩
              have hmax : ∀ (i' j' : ℕ) (_hi_gt : i < i') (hi' : i' < a_path.length)
                  (_hj1' : 1 ≤ j') (_hj' : j' + 1 < c_path.length),
                  ¬ W.G.Adj (a_path[i']'hi') (c_path[j']'(by omega)) := by
                intro i' j' hi_gt hi' hj1' hj' hadj'
                have hi'_mem : i' ∈ Is := Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr hi', by omega, j', hi', hj', hj1', hadj'⟩
                have hle' : i' ≤ i := Finset.le_max' Is i' hi'_mem
                omega
              exact prop13_case_13 W tb i j hi0 hi hj0 hj hadj hmax ih13
            · have hno13 : ∀ (i j : ℕ) (hi : i < a_path.length) (hj : j + 1 < c_path.length),
                  0 < i → 0 < j → ¬ W.G.Adj (a_path[i]'hi) (c_path[j]'(by omega)) :=
                fun i j hi hj hi0 hj0 hadj => h13 ⟨i, j, hi, hj, hi0, hj0, hadj⟩
              -- Case 1.4 (dispatches to Case 1.4.1 & Case 1.4.2)
              exact prop13_case_14 W tb hm hno11 hno12 hno13 ih13 ih14
    · -- Property 14
      intro T_cur a_path b_path c_path d_path x y pre hle
      have ih13 : ∀ (W' : WTriangulation V) (a' b' c' : List V)
          (tb' : IsThreeBoundary W' a' b' c'), W'.numEdges < T_cur.numEdges →
          ∃ A B : SimpleGraph (StellVert V), Property13Inv W' a' b' c' tb' A B :=
        fun W' a' b' c' tb' hlt => (ih W'.numEdges (by omega)).1 W' a' b' c' tb' le_rfl
      have ih14 : ∀ (T_sub : WTriangulation V) (a' b' c' d' : List V) (x' y' : ℕ)
          (pre' : Prop14Preconds T_sub a' b' c' d' x' y'), T_sub.numEdges < T_cur.numEdges →
          ∃ A B : SimpleGraph (StellVert V),
            Property14Inv T_sub a' b' c' d' x' y' pre' A B :=
        fun T_sub a' b' c' d' x' y' pre' hlt =>
          (ih T_sub.numEdges (by omega)).2 T_sub a' b' c' d' x' y' pre' le_rfl
      -- Case 2.1: `x = 0` and `y = a_path.length - 1`
      by_cases hbase : x = 0 ∧ y = a_path.length - 1
      · rcases hbase with ⟨rfl, rfl⟩
        exact prop14_case_21 T_cur pre ih13
      · -- Case 2.2: `(x, y) ≠ (0, a_path.length - 1)`
        have hne_base : (x, y) ≠ (0, a_path.length - 1) := fun h => hbase (Prod.mk.inj h)
        have hd0_ap : T_cur.G.Adj (d_path[0]'(by have := pre.hd_pos; omega))
            (a_path[a_path.length - 1]'(by have := pre.ha_len; omega)) := by
          rw [pre.hab_end]; exact pre.hd0_b1
        let res := case22_find_best_zw T_cur a_path d_path x y pre.hx pre.hy hne_base hd0_ap pre.hprev_a_nbr
        rcases res.hz_alt with hzx | ⟨hx_pos, hzx⟩
        · -- `z = x`, hence `y < w`
          have hy_lt_w : y < res.w := by
            have := res.hy_le
            have hne := res.hne
            by_contra h
            have hwy : res.w = y := by omega
            exact hne (Prod.ext hzx hwy)
          have hadj : T_cur.G.Adj (d_path[x]'pre.hx) (a_path[res.w]'res.hw_lt) := by
            have h := res.hadj (by rw [hzx]; exact pre.hx)
            simpa only [hzx] using h
          by_cases hw1 : res.w = y + 1
          · -- Case 2.2.1: `z = x`, `w = y + 1`
            have hy1_lt : y + 1 < a_path.length := hw1 ▸ res.hw_lt
            have hadj1 : T_cur.G.Adj (d_path[x]'pre.hx) (a_path[y + 1]'hy1_lt) := by
              simpa only [hw1] using hadj
            exact prop14_case_221 T_cur pre hy1_lt hadj1 ih14
          · -- Case 2.2.3: `z = x`, `y + 2 ≤ w`
            have hyw : y + 2 ≤ res.w := by omega
            have hmin_w : ∀ (w' : ℕ) (hw' : w' < a_path.length), y < w' → w' < res.w →
                ¬ T_cur.G.Adj (d_path[x]'pre.hx) (a_path[w']'hw') := by
              intro w' hw' hgt hlt
              have h := res.hw_min w' (by rw [hzx]; exact pre.hx) hw' (by omega) hlt
                (by intro heq; have := (Prod.mk.inj heq).2; omega)
              simpa only [hzx] using h
            exact prop14_case_223 T_cur pre hyw res.hw_lt hadj hmin_w ih13 ih14
        · -- `0 < x` and `z = x - 1`
          have hx1_lt : x - 1 < d_path.length := by have := pre.hx; omega
          have hadj : T_cur.G.Adj (d_path[x - 1]'hx1_lt) (a_path[res.w]'res.hw_lt) := by
            have h := res.hadj (by rw [hzx]; exact hx1_lt)
            simpa only [hzx] using h
          by_cases hwy : res.w = y
          · -- Case 2.2.2: `z = x - 1`, `w = y`
            have hadjy : T_cur.G.Adj (d_path[x - 1]'hx1_lt) (a_path[y]'pre.hy) := by
              simpa only [hwy] using hadj
            exact prop14_case_222 T_cur pre hx_pos hadjy ih14
          · -- Case 2.2.4: `z = x - 1`, `y < w`
            have hyw : y < res.w := by have := res.hy_le; omega
            have hno_dx : ∀ (w' : ℕ) (hw' : w' < a_path.length), y < w' →
                ¬ T_cur.G.Adj (d_path[x]'pre.hx) (a_path[w']'hw') := by
              intro w' hw' hgt
              exact res.hz_max x w' pre.hx hw' (by omega) le_rfl (by omega)
                (by intro heq; have := (Prod.mk.inj heq).2; omega)
            have hmin_w : ∀ (w' : ℕ) (hw' : w' < a_path.length), y ≤ w' → w' < res.w →
                ¬ T_cur.G.Adj (d_path[x - 1]'hx1_lt) (a_path[w']'hw') := by
              intro w' hw' hle' hlt
              have h := res.hw_min w' (by rw [hzx]; exact hx1_lt) hw' hle' hlt
                (by intro heq; have := (Prod.mk.inj heq).1; omega)
              simpa only [hzx] using h
            exact prop14_case_224 T_cur pre hx_pos hyw res.hw_lt hadj hno_dx hmin_w ih13 ih14

/-- **Gonçalves's Property 13**: Every `WTriangulation` with a chordless 3-boundary admits an
extendable stellation `(A, B)` satisfying conditions (a)–(g) of `Property13Inv`. -/
theorem property_13 (W : WTriangulation V) {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path) :
    ∃ A B : SimpleGraph (StellVert V), Property13Inv W a_path b_path c_path tb A B :=
  (property_13_and_14 W.numEdges).1 W a_path b_path c_path tb le_rfl

/-- **Gonçalves's Property 14**: Every `WTriangulation` satisfying `Prop14Preconds` at `(x, y)`
admits an extendable stellation `(A, B)` satisfying conditions (a)–(h) of `Property14Inv`. -/
theorem property_14 (T_cur : WTriangulation V) {a_path b_path c_path d_path : List V} {x y : ℕ}
    (pre : Prop14Preconds T_cur a_path b_path c_path d_path x y) :
    ∃ A B : SimpleGraph (StellVert V),
      Property14Inv T_cur a_path b_path c_path d_path x y pre A B :=
  (property_13_and_14 T_cur.numEdges).2 T_cur a_path b_path c_path d_path x y pre le_rfl

end

end OuterplanarPartition
