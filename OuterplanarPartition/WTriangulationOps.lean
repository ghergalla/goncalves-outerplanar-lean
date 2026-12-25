import OuterplanarPartition.WTriangulation

/-!
# Path Splitting and Outer-Vertex Fan Peeling for W-Triangulations

This module builds on `WTriangulation` to provide two high-level, ready-to-use combinatorial
operations used across all 11 cases of Gonçalves's proof (Properties 13 & 14):
1. `WTriangulation.outerArc` & `WTriangulation.splitAlongPath` (and `splitAlongChord`):
   Splits `W` along any simple interior path (or proper chord) `P` between two distinct outer
   vertices `iu ≠ iv` into two strictly smaller `WTriangulation`s with exact vertex, edge,
   and inner-face partition.
2. `WTriangulation.peelOuterVertexFan`:
   Sweeps CW around a chordless outer vertex `v` (when `4 ≤ W.outerCycle.length`) to obtain
   its exact neighbor fan `[e_0, ..., e_t]` (`t ≥ 1`, completely chordless in `W.G`), the `t`
   incident triangular inner faces, and the remaining `WTriangulation` `T1` with
   `T1.verts = W.verts.erase v`, `T1.G = deleteVert W.G v`, `T1.numEdges < W.numEdges`, and
   `W.innerFaces = T1.innerFaces ⊔ fanFaces`.
-/

namespace OuterplanarPartition

open Equiv SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Helper Lemmas on `outerArc` -/

section OuterArc

/-- Forward cyclic distance from `iu` to `iv` in `Fin n`. -/
def outerDist {n : ℕ} (iu iv : Fin n) : ℕ :=
  (iv.val + n - iu.val) % n

lemma outerDist_lt {n : ℕ} (hn : 0 < n) (iu iv : Fin n) : outerDist iu iv < n :=
  Nat.mod_lt _ hn

lemma outerDist_pos_of_ne {n : ℕ} {iu iv : Fin n} (hne : iu ≠ iv) : 0 < outerDist iu iv := by
  have hi := iu.isLt; have hj := iv.isLt
  have hne' : iu.val ≠ iv.val := fun h => hne (Fin.ext h)
  unfold outerDist
  by_cases h : iu.val < iv.val
  · have : iv.val + n - iu.val = (iv.val - iu.val) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma outerDist_add_symm {n : ℕ} {iu iv : Fin n} (hne : iu ≠ iv) :
    outerDist iu iv + outerDist iv iu = n := by
  have hi := iu.isLt; have hj := iv.isLt
  have hne' : iu.val ≠ iv.val := fun h => hne (Fin.ext h)
  unfold outerDist
  by_cases h : iu.val < iv.val
  · have h1 : iv.val + n - iu.val = (iv.val - iu.val) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have h2 : iu.val + n - iv.val = (iu.val - iv.val) + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma outerDist_step_eq {n : ℕ} (_hn : 0 < n) (iu iv : Fin n) :
    (iu.val + outerDist iu iv) % n = iv.val := by
  have hi := iu.isLt; have hj := iv.isLt
  unfold outerDist
  rw [Nat.add_mod_mod]
  have : iu.val + (iv.val + n - iu.val) = iv.val + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma outerDist_ge_two_of_ne_cycNext {n : ℕ} {hL : 3 ≤ n} {iu iv : Fin n}
    (hne : iu ≠ iv) (hn1 : cycNext hL iu ≠ iv) : 2 ≤ outerDist iu iv := by
  have hpos := outerDist_pos_of_ne hne
  by_contra hlt; push Not at hlt
  have h1 : outerDist iu iv = 1 := by omega
  apply hn1
  apply Fin.ext
  have := outerDist_step_eq (by omega : 0 < n) iu iv
  rw [h1] at this
  exact this

/-- CCW boundary arc of `W.outerCycle` from `iu` to `iv` (inclusive). -/
def WTriangulation.outerArc (W : WTriangulation V) (iu iv : Fin W.outerCycle.length) : List V :=
  (List.range (outerDist iu iv + 1)).map
    (fun m => W.outerCycle.get ⟨(iu.val + m) % W.outerCycle.length,
      Nat.mod_lt _ (by have := W.houter_len; omega)⟩)

lemma WTriangulation.outerArc_length (W : WTriangulation V) (iu iv : Fin W.outerCycle.length) :
    (W.outerArc iu iv).length = outerDist iu iv + 1 := by
  simp [outerArc]

lemma WTriangulation.outerArc_getElem (W : WTriangulation V) (iu iv : Fin W.outerCycle.length)
    (m : ℕ) (hm : m < (W.outerArc iu iv).length) :
    (W.outerArc iu iv)[m] =
      W.outerCycle.get ⟨(iu.val + m) % W.outerCycle.length,
        Nat.mod_lt _ (by have := W.houter_len; omega)⟩ := by
  simp [outerArc]

lemma WTriangulation.outerArc_head (W : WTriangulation V) (iu iv : Fin W.outerCycle.length) :
    (W.outerArc iu iv)[0]'(by rw [W.outerArc_length]; omega) = W.outerCycle.get iu := by
  rw [W.outerArc_getElem]
  congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt iu.isLt]

lemma WTriangulation.outerArc_last (W : WTriangulation V) (iu iv : Fin W.outerCycle.length) :
    (W.outerArc iu iv)[outerDist iu iv]'(by rw [W.outerArc_length]; omega) = W.outerCycle.get iv := by
  rw [W.outerArc_getElem]
  congr 1; apply Fin.ext
  exact outerDist_step_eq (by have := W.houter_len; omega) iu iv

lemma WTriangulation.outerArc_nodup (W : WTriangulation V) (iu iv : Fin W.outerCycle.length) :
    (W.outerArc iu iv).Nodup := by
  unfold outerArc
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hab
  simp only [List.mem_range] at ha hb
  have hlt := outerDist_lt (by have := W.houter_len; omega) iu iv
  have hfin := (List.nodup_iff_injective_get.mp W.houter_nodup) hab
  have hval := congrArg Fin.val hfin
  dsimp at hval
  have hn := W.houter_len
  have ha' : a < W.outerCycle.length := by omega
  have hb' : b < W.outerCycle.length := by omega
  have hiu := iu.isLt
  by_cases ha1 : iu.val + a < W.outerCycle.length <;> by_cases hb1 : iu.val + b < W.outerCycle.length
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hval; omega
  · rw [Nat.mod_eq_of_lt ha1] at hval
    have : iu.val + b = (iu.val + b - W.outerCycle.length) + W.outerCycle.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [Nat.mod_eq_of_lt hb1] at hval
    have : iu.val + a = (iu.val + a - W.outerCycle.length) + W.outerCycle.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · have h1 : iu.val + a = (iu.val + a - W.outerCycle.length) + W.outerCycle.length := by omega
    have h2 : iu.val + b = (iu.val + b - W.outerCycle.length) + W.outerCycle.length := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega

lemma WTriangulation.outerArc_subset_outer (W : WTriangulation V) (iu iv : Fin W.outerCycle.length) :
    ∀ x ∈ W.outerArc iu iv, x ∈ W.outerCycle := by
  intro x hx
  simp only [outerArc, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨_, _, rfl⟩
  exact List.get_mem _ _

lemma WTriangulation.outerArc_inter (W : WTriangulation V) {iu iv : Fin W.outerCycle.length}
    (hne : iu ≠ iv) :
    (W.outerArc iu iv).toFinset ∩ (W.outerArc iv iu).toFinset =
      {W.outerCycle.get iu, W.outerCycle.get iv} := by
  have hsum := outerDist_add_symm hne
  have hn := W.houter_len
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, outerArc, List.mem_map, List.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have hfin := (List.nodup_iff_injective_get.mp W.houter_nodup) hba
    have hval := congrArg Fin.val hfin
    dsimp at hval
    have hstep := outerDist_step_eq (by omega : 0 < W.outerCycle.length) iu iv
    have heq2 : (iu.val + (outerDist iu iv + b)) % W.outerCycle.length = (iu.val + a) % W.outerCycle.length := by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, hstep, hval]
    have hiu := iu.isLt
    have hdiff : (outerDist iu iv + b) % W.outerCycle.length = a % W.outerCycle.length := by
      have hsub_mod : ∀ p q : ℕ, p < W.outerCycle.length → q < W.outerCycle.length →
          (iu.val + p) % W.outerCycle.length = (iu.val + q) % W.outerCycle.length → p = q := by
        intro p q hp hq hpq
        by_cases h1 : iu.val + p < W.outerCycle.length <;> by_cases h2 : iu.val + q < W.outerCycle.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hpq; omega
        · rw [Nat.mod_eq_of_lt h1] at hpq
          have : iu.val + q = (iu.val + q - W.outerCycle.length) + W.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hpq; omega
        · rw [Nat.mod_eq_of_lt h2] at hpq
          have : iu.val + p = (iu.val + p - W.outerCycle.length) + W.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hpq; omega
        · have h1' : iu.val + p = (iu.val + p - W.outerCycle.length) + W.outerCycle.length := by omega
          have h2' : iu.val + q = (iu.val + q - W.outerCycle.length) + W.outerCycle.length := by omega
          rw [h1', h2', Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hpq; omega
      apply hsub_mod _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      rw [Nat.add_mod_mod, Nat.add_mod_mod]; exact heq2
    have ha_lt : a < W.outerCycle.length := by
      have := outerDist_pos_of_ne hne.symm; omega
    rw [Nat.mod_eq_of_lt ha_lt] at hdiff
    by_cases hlt : outerDist iu iv + b < W.outerCycle.length
    · rw [Nat.mod_eq_of_lt hlt] at hdiff
      have ha_eq : a = outerDist iu iv := by omega
      right; subst ha_eq; congr 1; apply Fin.ext; exact hstep
    · have hsum_eq : outerDist iu iv + b = W.outerCycle.length := by omega
      rw [hsum_eq, Nat.mod_self] at hdiff
      left; subst hdiff; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hiu]
  · rintro (rfl | rfl)
    · refine ⟨⟨0, by omega, by congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt iu.isLt]⟩,
              ⟨outerDist iv iu, by omega, by congr 1; apply Fin.ext; exact outerDist_step_eq (by omega) iv iu⟩⟩
    · refine ⟨⟨outerDist iu iv, by omega, by congr 1; apply Fin.ext; exact outerDist_step_eq (by omega) iu iv⟩,
              ⟨0, by omega, by congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt iv.isLt]⟩⟩

end OuterArc

/-! ### `WTriangulation.splitAlongPath` & `WTriangulation.splitAlongChord` -/

section SplitAlongPathWrapper

variable (W : WTriangulation V)

/-- Extract the strictly interior vertices of a path `P` (dropping head and last). -/
def pathInterior (P : List V) : List V :=
  P.tail.dropLast

omit [Fintype V] [DecidableEq V] in
lemma pathInterior_length {P : List V} (hP : 2 ≤ P.length) :
    (pathInterior P).length = P.length - 2 := by
  simp [pathInterior]; omega

omit [Fintype V] [DecidableEq V] in
lemma pathInterior_getElem {P : List V} (hP : 2 ≤ P.length) (m : ℕ) (hm : m < (pathInterior P).length) :
    (pathInterior P)[m] = P[m + 1]'(by rw [pathInterior_length hP] at hm; omega) := by
  simp only [pathInterior, List.getElem_dropLast, List.getElem_tail]

omit [Fintype V] [DecidableEq V] in
lemma pathInterior_nodup {P : List V} (hn : P.Nodup) : (pathInterior P).Nodup :=
  (hn.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)

/-- Split `W` along any simple path `P` (`2 ≤ P.length`) connecting two distinct outer vertices
`iu ≠ iv`, with all internal vertices of `P` off `W.outerCycle` (and if `P.length = 2`,
`{iu, iv}` is a proper chord, not an outer edge).
- `C1 = W.outerArc iu iv ++ (pathInterior P).reverse` (CCW arc `iu → iv`, then `P` reversed `iv → iu`)
- `C2 = W.outerArc iv iu ++ pathInterior P` (CCW arc `iv → iu`, then `P` forward `iu → iv`) -/
def WTriangulation.splitAlongPath
    (iu iv : Fin W.outerCycle.length) (hne : iu ≠ iv)
    (P : List V) (hP_len : 2 ≤ P.length) (hP_nodup : P.Nodup)
    (hP_head : P[0]'(by omega) = W.outerCycle.get iu)
    (hP_last : P[P.length - 1]'(by omega) = W.outerCycle.get iv)
    (hP_adj : ∀ (k : ℕ) (hk : k + 1 < P.length),
      W.G.Adj (P[k]'(by omega)) (P[k + 1]'hk))
    (hP_int : ∀ (k : ℕ) (hk : k < P.length), 0 < k → k + 1 < P.length → P[k]'hk ∉ W.outerCycle)
    (hproper : P.length = 2 → cycNext W.houter_len iu ≠ iv ∧ cycNext W.houter_len iv ≠ iu) :
    PathSplitResult W P
      (W.outerArc iu iv ++ (pathInterior P).reverse)
      (W.outerArc iv iu ++ pathInterior P) := by
  let d1 := outerDist iu iv
  let d2 := outerDist iv iu
  let P_int := pathInterior P
  let C1 := W.outerArc iu iv ++ P_int.reverse
  let C2 := W.outerArc iv iu ++ P_int
  have hn := W.houter_len
  have hd1_pos : 0 < d1 := outerDist_pos_of_ne hne
  have hd2_pos : 0 < d2 := outerDist_pos_of_ne hne.symm
  have hd_sum : d1 + d2 = W.outerCycle.length := outerDist_add_symm hne
  have hPint_len : P_int.length = P.length - 2 := pathInterior_length hP_len
  have hC1_len : C1.length = d1 + P.length - 1 := by
    simp only [C1, List.length_append, W.outerArc_length, List.length_reverse, hPint_len, d1]; omega
  have hC2_len : C2.length = d2 + P.length - 1 := by
    simp only [C2, List.length_append, W.outerArc_length, hPint_len, d2]; omega
  have hL1 : 3 ≤ C1.length := by
    by_cases h2 : P.length = 2
    · have := outerDist_ge_two_of_ne_cycNext hne (hproper h2).1
      change 2 ≤ d1 at this; omega
    · omega
  have hL2 : 3 ≤ C2.length := by
    by_cases h2 : P.length = 2
    · have := outerDist_ge_two_of_ne_cycNext hne.symm (hproper h2).2
      change 2 ≤ d2 at this; omega
    · omega
  have hPint_not_outer : ∀ x ∈ P_int, x ∉ W.outerCycle := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [pathInterior_getElem hP_len m hm]
    exact hP_int (m + 1) (by omega) (by omega) (by omega)
  have hPint_nodup : P_int.Nodup := pathInterior_nodup hP_nodup
  have hn1 : C1.Nodup := by
    refine List.nodup_append.mpr ⟨W.outerArc_nodup iu iv, List.nodup_reverse.mpr hPint_nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact hPint_not_outer x (List.mem_reverse.mp hy) (W.outerArc_subset_outer iu iv x hx)
  have hn2 : C2.Nodup := by
    refine List.nodup_append.mpr ⟨W.outerArc_nodup iv iu, hPint_nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact hPint_not_outer x hy (W.outerArc_subset_outer iv iu x hx)
  have hC1_arc : ∀ (m : ℕ) (hm : m ≤ d1),
      C1.get ⟨m, by omega⟩ =
        W.outerCycle.get ⟨(iu.val + m) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := fun m hm => by
    simp only [C1, List.get_eq_getElem]
    rw [List.getElem_append_left (by rw [W.outerArc_length]; change m < d1 + 1; omega)]
    exact W.outerArc_getElem iu iv m (by rw [W.outerArc_length]; change m < d1 + 1; omega)
  have hC2_arc : ∀ (m : ℕ) (hm : m ≤ d2),
      C2.get ⟨m, by omega⟩ =
        W.outerCycle.get ⟨(iv.val + m) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := fun m hm => by
    simp only [C2, List.get_eq_getElem]
    rw [List.getElem_append_left (by rw [W.outerArc_length]; change m < d2 + 1; omega)]
    exact W.outerArc_getElem iv iu m (by rw [W.outerArc_length]; change m < d2 + 1; omega)
  have hC1_path : ∀ (r : ℕ) (hr : r < P.length),
      C1.get ⟨(d1 + r) % C1.length, Nat.mod_lt _ (by omega)⟩ = P[P.length - 1 - r]'(by omega) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      have hidx : (⟨(d1 + 0) % C1.length, Nat.mod_lt _ (by omega)⟩ : Fin C1.length) = ⟨d1, by omega⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (show d1 < C1.length by omega)])
      rw [hidx, hC1_arc d1 le_rfl]
      have hiv_eq : (⟨(iu.val + d1) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ : Fin W.outerCycle.length) = iv :=
        Fin.ext (outerDist_step_eq (by omega) iu iv)
      rw [hiv_eq]
      exact hP_last.symm.trans (by congr 1)
    · by_cases hrl : r = P.length - 1
      · subst hrl
        have hidx : (⟨(d1 + (P.length - 1)) % C1.length, Nat.mod_lt _ (by omega)⟩ : Fin C1.length) = ⟨0, by omega⟩ :=
          Fin.ext (by change (d1 + (P.length - 1)) % C1.length = 0; rw [show d1 + (P.length - 1) = C1.length by omega, Nat.mod_self])
        rw [hidx, hC1_arc 0 (Nat.zero_le _)]
        have hiu_eq : (⟨(iu.val + 0) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ : Fin W.outerCycle.length) = iu :=
          Fin.ext (by simp [Nat.mod_eq_of_lt iu.isLt])
        rw [hiu_eq]
        exact hP_head.symm.trans (by congr 1; omega)
      · have hmod : (d1 + r) % C1.length = d1 + r := Nat.mod_eq_of_lt (by omega)
        simp only [C1, List.get_eq_getElem, hmod]
        rw [List.getElem_append_right (by rw [W.outerArc_length]; omega)]
        rw [List.getElem_reverse]
        rw [pathInterior_getElem hP_len]
        congr 1; simp only [W.outerArc_length, hPint_len, d1]; omega
  have hC2_path : ∀ (r : ℕ) (hr : r < P.length),
      C2.get ⟨(d2 + r) % C2.length, Nat.mod_lt _ (by omega)⟩ = P[r]'hr := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      have hidx : (⟨(d2 + 0) % C2.length, Nat.mod_lt _ (by omega)⟩ : Fin C2.length) = ⟨d2, by omega⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (show d2 < C2.length by omega)])
      rw [hidx, hC2_arc d2 le_rfl]
      have hiu_eq : (⟨(iv.val + d2) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ : Fin W.outerCycle.length) = iu :=
        Fin.ext (outerDist_step_eq (by omega) iv iu)
      rw [hiu_eq, hP_head]
    · by_cases hrl : r = P.length - 1
      · subst hrl
        have hidx : (⟨(d2 + (P.length - 1)) % C2.length, Nat.mod_lt _ (by omega)⟩ : Fin C2.length) = ⟨0, by omega⟩ :=
          Fin.ext (by change (d2 + (P.length - 1)) % C2.length = 0; rw [show d2 + (P.length - 1) = C2.length by omega, Nat.mod_self])
        rw [hidx, hC2_arc 0 (Nat.zero_le _)]
        have hiv_eq : (⟨(iv.val + 0) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ : Fin W.outerCycle.length) = iv :=
          Fin.ext (by simp [Nat.mod_eq_of_lt iv.isLt])
        rw [hiv_eq, hP_last]
      · have hmod : (d2 + r) % C2.length = d2 + r := Nat.mod_eq_of_lt (by omega)
        simp only [C2, List.get_eq_getElem, hmod]
        rw [List.getElem_append_right (by rw [W.outerArc_length]; omega)]
        rw [pathInterior_getElem hP_len]
        congr 1; simp only [W.outerArc_length, d2]; omega
  have hC1_edge : ∀ i : Fin C1.length,
      (i.val < d1 →
        (C1.get i, C1.get (cycNext hL1 i)) =
          (W.outerCycle.get ⟨(iu.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩,
           W.outerCycle.get (cycNext W.houter_len ⟨(iu.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩))) ∧
      (d1 ≤ i.val →
        (C1.get i, C1.get (cycNext hL1 i)) =
          (P[P.length - 1 - (i.val - d1)]'(by omega),
           P[P.length - 2 - (i.val - d1)]'(by omega))) := by
    intro i; constructor
    · intro hlt
      have h1 := hC1_arc i.val (by omega)
      have h2 := hC1_arc (i.val + 1) (by omega)
      have hni : cycNext hL1 i = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by simp [cycNext, Nat.mod_eq_of_lt (show i.val + 1 < C1.length by omega)])
      have hnj : cycNext W.houter_len ⟨(iu.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ =
          ⟨(iu.val + (i.val + 1)) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp only [cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc])
      rw [hni, hnj]
      exact Prod.ext h1 h2
    · intro hge
      let r := i.val - d1
      have hi_eq : i = ⟨(d1 + r) % C1.length, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by change i.val = (d1 + r) % C1.length; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hni_eq : cycNext hL1 i = ⟨(d1 + (r + 1)) % C1.length, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp only [cycNext]; congr 1; omega)
      apply Prod.ext
      · exact (congrArg C1.get hi_eq).trans (hC1_path r (by omega))
      · exact (congrArg C1.get hni_eq).trans ((hC1_path (r + 1) (by omega)).trans (by congr 1; omega))
  have hC2_edge : ∀ k : Fin C2.length,
      (k.val < d2 →
        (C2.get k, C2.get (cycNext hL2 k)) =
          (W.outerCycle.get ⟨(iv.val + k.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩,
           W.outerCycle.get (cycNext W.houter_len ⟨(iv.val + k.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩))) ∧
      (d2 ≤ k.val →
        (C2.get k, C2.get (cycNext hL2 k)) =
          (P[k.val - d2]'(by omega),
           P[k.val - d2 + 1]'(by omega))) := by
    intro k; constructor
    · intro hlt
      have h1 := hC2_arc k.val (by omega)
      have h2 := hC2_arc (k.val + 1) (by omega)
      have hnk : cycNext hL2 k = ⟨k.val + 1, by omega⟩ :=
        Fin.ext (by simp [cycNext, Nat.mod_eq_of_lt (show k.val + 1 < C2.length by omega)])
      have hnj : cycNext W.houter_len ⟨(iv.val + k.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ =
          ⟨(iv.val + (k.val + 1)) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp only [cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc])
      rw [hnk, hnj]
      exact Prod.ext h1 h2
    · intro hge
      let r := k.val - d2
      have hk_eq : k = ⟨(d2 + r) % C2.length, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by change k.val = (d2 + r) % C2.length; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hnk_eq : cycNext hL2 k = ⟨(d2 + (r + 1)) % C2.length, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp only [cycNext]; congr 1; omega)
      apply Prod.ext
      · exact (congrArg C2.get hk_eq).trans (hC2_path r (by omega))
      · exact (congrArg C2.get hnk_eq).trans (hC2_path (r + 1) (by omega))
  have ha1 : ∀ i : Fin C1.length, W.G.Adj (C1.get i) (C1.get (cycNext hL1 i)) := fun i => by
    by_cases h : i.val < d1
    · have he := (hC1_edge i).1 h
      have h1 : C1.get i = W.outerCycle.get ⟨(iu.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := congrArg Prod.fst he
      have h2 : C1.get (cycNext hL1 i) = W.outerCycle.get (cycNext W.houter_len ⟨(iu.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩) := congrArg Prod.snd he
      rw [h1, h2]; exact W.houter_adj _
    · have he := (hC1_edge i).2 (by omega)
      have h1 : C1.get i = P[P.length - 1 - (i.val - d1)]'(by omega) := congrArg Prod.fst he
      have h2 : C1.get (cycNext hL1 i) = P[P.length - 2 - (i.val - d1)]'(by omega) := congrArg Prod.snd he
      rw [h1, h2]
      have hstep := hP_adj (P.length - 2 - (i.val - d1)) (by omega)
      have hidx : P[P.length - 2 - (i.val - d1) + 1]'(by omega) = P[P.length - 1 - (i.val - d1)]'(by omega) := by
        congr 1; omega
      rw [← hidx]; exact (W.G.adj_comm _ _).mp hstep
  have ha2 : ∀ k : Fin C2.length, W.G.Adj (C2.get k) (C2.get (cycNext hL2 k)) := fun k => by
    by_cases h : k.val < d2
    · have he := (hC2_edge k).1 h
      have h1 : C2.get k = W.outerCycle.get ⟨(iv.val + k.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := congrArg Prod.fst he
      have h2 : C2.get (cycNext hL2 k) = W.outerCycle.get (cycNext W.houter_len ⟨(iv.val + k.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩) := congrArg Prod.snd he
      rw [h1, h2]; exact W.houter_adj _
    · have he := (hC2_edge k).2 (by omega)
      have h1 : C2.get k = P[k.val - d2]'(by omega) := congrArg Prod.fst he
      have h2 : C2.get (cycNext hL2 k) = P[k.val - d2 + 1]'(by omega) := congrArg Prod.snd he
      rw [h1, h2]; exact hP_adj (k.val - d2) (by omega)
  have hC1_has_outer : ∃ (i : Fin C1.length) (j : Fin W.outerCycle.length),
      (C1.get i, C1.get (cycNext hL1 i)) = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) := by
    refine ⟨⟨0, by omega⟩, ⟨(iu.val + 0) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
    exact (hC1_edge ⟨0, by omega⟩).1 hd1_pos
  have hC2_has_outer : ∃ (k : Fin C2.length) (j : Fin W.outerCycle.length),
      (C2.get k, C2.get (cycNext hL2 k)) = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) := by
    refine ⟨⟨0, by omega⟩, ⟨(iv.val + 0) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
    exact (hC2_edge ⟨0, by omega⟩).1 hd2_pos
  have hP_no_outer_edge : ∀ (r : ℕ) (hr : r + 1 < P.length) (j : Fin W.outerCycle.length),
      (P[r]'(by omega), P[r + 1]'hr) ≠ (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) ∧
      (P[r]'(by omega), P[r + 1]'hr) ≠ (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) := by
    intro r hr j
    by_cases h2 : P.length = 2
    · have hr0 : r = 0 := by omega
      subst hr0
      have hp0 : P[0]'(by omega) = W.outerCycle.get iu := hP_head
      have hp1 : P[1]'hr = W.outerCycle.get iv := (by congr 1; omega : P[1]'hr = P[P.length - 1]'(by omega)).trans hP_last
      rw [hp0, hp1]
      constructor
      · intro heq
        have h1 : iu = j := (List.nodup_iff_injective_get.mp W.houter_nodup) (congrArg Prod.fst heq)
        have h2' : iv = cycNext W.houter_len j := (List.nodup_iff_injective_get.mp W.houter_nodup) (congrArg Prod.snd heq)
        exact (hproper h2).1 (h1 ▸ h2'.symm)
      · intro heq
        have h1 : iu = cycNext W.houter_len j := (List.nodup_iff_injective_get.mp W.houter_nodup) (congrArg Prod.fst heq)
        have h2' : iv = j := (List.nodup_iff_injective_get.mp W.houter_nodup) (congrArg Prod.snd heq)
        exact (hproper h2).2 (h2' ▸ h1.symm)
    · by_cases hr0 : 0 < r
      · have hnot := hP_int r (by omega) hr0 hr
        exact ⟨fun h => hnot ((Prod.mk.inj h).1 ▸ List.get_mem _ _),
               fun h => hnot ((Prod.mk.inj h).1 ▸ List.get_mem _ _)⟩
      · have hnot := hP_int (r + 1) hr (by omega) (by omega)
        exact ⟨fun h => hnot ((Prod.mk.inj h).2 ▸ List.get_mem _ _),
               fun h => hnot ((Prod.mk.inj h).2 ▸ List.get_mem _ _)⟩
  have houter_ccw_ne_cw : ∀ j₁ j₂ : Fin W.outerCycle.length,
      (W.outerCycle.get j₁, W.outerCycle.get (cycNext W.houter_len j₁)) ≠
      (W.outerCycle.get (cycNext W.houter_len j₂), W.outerCycle.get j₂) := by
    intro j₁ j₂ heq
    exact W.outerDartCCW_not_outer j₁ ⟨j₂, Subtype.ext heq⟩
  have harc_disj : ∀ (m₁ : ℕ) (_ : m₁ < d1) (m₂ : ℕ) (_ : m₂ < d2),
      (iu.val + m₁) % W.outerCycle.length ≠ (iv.val + m₂) % W.outerCycle.length := by
    intro m₁ hm1 m₂ hm2 heq
    have hstep := outerDist_step_eq (by omega : 0 < W.outerCycle.length) iu iv
    have heq2 : (iu.val + (d1 + m₂)) % W.outerCycle.length = (iu.val + m₁) % W.outerCycle.length := by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod]; change ((iu.val + outerDist iu iv) % _ + m₂) % _ = _
      rw [hstep, heq]
    have hiu := iu.isLt
    have hm1_lt : m₁ < W.outerCycle.length := by omega
    have hdm2_lt : d1 + m₂ < W.outerCycle.length := by omega
    by_cases h1 : iu.val + (d1 + m₂) < W.outerCycle.length <;> by_cases h2 : iu.val + m₁ < W.outerCycle.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq2; omega
    · rw [Nat.mod_eq_of_lt h1] at heq2
      have : iu.val + m₁ = (iu.val + m₁ - W.outerCycle.length) + W.outerCycle.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq2; omega
    · rw [Nat.mod_eq_of_lt h2] at heq2
      have : iu.val + (d1 + m₂) = (iu.val + (d1 + m₂) - W.outerCycle.length) + W.outerCycle.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq2; omega
    · have h1' : iu.val + (d1 + m₂) = (iu.val + (d1 + m₂) - W.outerCycle.length) + W.outerCycle.length := by omega
      have h2' : iu.val + m₁ = (iu.val + m₁ - W.outerCycle.length) + W.outerCycle.length := by omega
      rw [h1', h2', Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq2; omega
  have hC1_fwd : ∀ i : Fin C1.length,
      (∃ j : Fin W.outerCycle.length, (C1.get i, C1.get (cycNext hL1 i)) = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j))) ∨
      (∃ k : Fin C2.length, (C1.get i, C1.get (cycNext hL1 i)) = (C2.get (cycNext hL2 k), C2.get k)) := by
    intro i
    by_cases h : i.val < d1
    · left; exact ⟨⟨(iu.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩, (hC1_edge i).1 h⟩
    · right
      let k : Fin C2.length := ⟨d2 + (P.length - 2 - (i.val - d1)), by omega⟩
      refine ⟨k, ?_⟩
      rw [(hC1_edge i).2 (by omega)]
      have he2 := (hC2_edge k).2 (by simp [k])
      have hk1 : C2.get k = P[k.val - d2]'(by omega) := (Prod.mk.inj he2).1
      have hk2 : C2.get (cycNext hL2 k) = P[k.val - d2 + 1]'(by omega) := (Prod.mk.inj he2).2
      rw [hk1, hk2]
      have hkval : k.val - d2 = P.length - 2 - (i.val - d1) := by dsimp [k]; omega
      exact Prod.ext
        (by simp_rw [show P.length - 1 - (i.val - d1) = k.val - d2 + 1 by omega])
        (by simp_rw [show P.length - 2 - (i.val - d1) = k.val - d2 by omega])
  have hC2_fwd : ∀ k : Fin C2.length,
      (∃ j : Fin W.outerCycle.length, (C2.get k, C2.get (cycNext hL2 k)) = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j))) ∨
      (∃ i : Fin C1.length, (C2.get k, C2.get (cycNext hL2 k)) = (C1.get (cycNext hL1 i), C1.get i)) := by
    intro k
    by_cases h : k.val < d2
    · left; exact ⟨⟨(iv.val + k.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩, (hC2_edge k).1 h⟩
    · right
      let i : Fin C1.length := ⟨d1 + (P.length - 2 - (k.val - d2)), by omega⟩
      refine ⟨i, ?_⟩
      rw [(hC2_edge k).2 (by omega)]
      have he1 := (hC1_edge i).2 (by simp [i])
      have hi1 : C1.get i = P[P.length - 1 - (i.val - d1)]'(by omega) := (Prod.mk.inj he1).1
      have hi2 : C1.get (cycNext hL1 i) = P[P.length - 2 - (i.val - d1)]'(by omega) := (Prod.mk.inj he1).2
      rw [hi1, hi2]
      have hival : i.val - d1 = P.length - 2 - (k.val - d2) := by dsimp [i]; omega
      exact Prod.ext
        (by simp_rw [show k.val - d2 = P.length - 2 - (i.val - d1) by omega])
        (by simp_rw [show k.val - d2 + 1 = P.length - 1 - (i.val - d1) by omega])
  have houter_cover : ∀ j : Fin W.outerCycle.length,
      (∃ i : Fin C1.length, (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) = (C1.get i, C1.get (cycNext hL1 i))) ∨
      (∃ k : Fin C2.length, (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) = (C2.get k, C2.get (cycNext hL2 k))) := by
    intro j
    let m := outerDist iu j
    have hm_lt : m < W.outerCycle.length := outerDist_lt (by omega) iu j
    have hm_step : (iu.val + m) % W.outerCycle.length = j.val := outerDist_step_eq (by omega) iu j
    by_cases hlt : m < d1
    · left
      let i : Fin C1.length := ⟨m, by omega⟩
      refine ⟨i, ?_⟩
      rw [(hC1_edge i).1 hlt]
      have hidx : (⟨(iu.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ : Fin W.outerCycle.length) = j :=
        Fin.ext hm_step
      rw [hidx]
    · right
      let m2 := m - d1
      have hm2_lt : m2 < d2 := by omega
      let k : Fin C2.length := ⟨m2, by omega⟩
      refine ⟨k, ?_⟩
      rw [(hC2_edge k).1 hm2_lt]
      have hidx : (⟨(iv.val + k.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ : Fin W.outerCycle.length) = j := by
        apply Fin.ext
        have hstep := outerDist_step_eq (by omega : 0 < W.outerCycle.length) iu iv
        change (iv.val + m2) % W.outerCycle.length = j.val
        rw [← hstep, Nat.mod_add_mod, Nat.add_assoc]
        have : outerDist iu iv + m2 = m := by omega
        rw [this, hm_step]
      rw [hidx]
  have hC1_no_outer_CW : ∀ (i : Fin C1.length) (j : Fin W.outerCycle.length),
      (C1.get i, C1.get (cycNext hL1 i)) ≠ (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) := by
    intro i j
    by_cases h : i.val < d1
    · rw [(hC1_edge i).1 h]; exact houter_ccw_ne_cw _ j
    · rw [(hC1_edge i).2 (by omega)]
      intro heq
      have hstep := (hP_no_outer_edge (P.length - 2 - (i.val - d1)) (by omega) j).1
      apply hstep
      have hidx : P[P.length - 2 - (i.val - d1) + 1]'(by omega) = P[P.length - 1 - (i.val - d1)]'(by omega) := by
        congr 1; omega
      exact Prod.ext (congrArg Prod.snd heq) (hidx.trans (congrArg Prod.fst heq))
  have hC2_no_outer_CW : ∀ (k : Fin C2.length) (j : Fin W.outerCycle.length),
      (C2.get k, C2.get (cycNext hL2 k)) ≠ (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) := by
    intro k j
    by_cases h : k.val < d2
    · rw [(hC2_edge k).1 h]; exact houter_ccw_ne_cw _ j
    · rw [(hC2_edge k).2 (by omega)]
      exact (hP_no_outer_edge (k.val - d2) (by omega) j).2
  have hC1_C2_no_same : ∀ (i : Fin C1.length) (k : Fin C2.length),
      (C1.get i, C1.get (cycNext hL1 i)) ≠ (C2.get k, C2.get (cycNext hL2 k)) := by
    intro i k
    by_cases h1 : i.val < d1 <;> by_cases h2 : k.val < d2
    · rw [(hC1_edge i).1 h1, (hC2_edge k).1 h2]
      intro heq
      have hfin := (List.nodup_iff_injective_get.mp W.houter_nodup) (congrArg Prod.fst heq)
      exact harc_disj i.val h1 k.val h2 (congrArg Fin.val hfin)
    · rw [(hC1_edge i).1 h1, (hC2_edge k).2 (by omega)]
      exact (hP_no_outer_edge (k.val - d2) (by omega) _).1.symm
    · rw [(hC1_edge i).2 (by omega), (hC2_edge k).1 h2]
      intro heq
      have hidx : P[P.length - 2 - (i.val - d1) + 1]'(by omega) = P[P.length - 1 - (i.val - d1)]'(by omega) := by
        congr 1; omega
      exact (hP_no_outer_edge (P.length - 2 - (i.val - d1)) (by omega) _).2
        (Prod.ext (congrArg Prod.snd heq) (hidx.trans (congrArg Prod.fst heq)))
    · rw [(hC1_edge i).2 (by omega), (hC2_edge k).2 (by omega)]
      intro heq
      have h1' := (List.nodup_iff_injective_get.mp hP_nodup) (congrArg Prod.fst heq :
        P.get ⟨P.length - 1 - (i.val - d1), by omega⟩ = P.get ⟨k.val - d2, by omega⟩)
      have h2' := (List.nodup_iff_injective_get.mp hP_nodup) (congrArg Prod.snd heq :
        P.get ⟨P.length - 2 - (i.val - d1), by omega⟩ = P.get ⟨k.val - d2 + 1, by omega⟩)
      have h1v := congrArg Fin.val h1'
      have h2v := congrArg Fin.val h2'
      dsimp at h1v h2v; omega
  have hC_inter_verts : C1.toFinset ∩ C2.toFinset = P.toFinset := by
    have hP_fin : P.toFinset = {W.outerCycle.get iu, W.outerCycle.get iv} ∪ P_int.toFinset := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
        by_cases hm0 : m = 0
        · left; left; subst hm0; exact hP_head
        · by_cases hml : m = P.length - 1
          · left; right; subst hml; exact hP_last
          · right
            refine List.mem_iff_getElem.mpr ⟨m - 1, by omega, ?_⟩
            rw [pathInterior_getElem hP_len]; congr 1; omega
      · rintro ((rfl | rfl) | hx)
        · rw [← hP_head]; exact List.getElem_mem _
        · rw [← hP_last]; exact List.getElem_mem _
        · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
          rw [pathInterior_getElem hP_len]; exact List.getElem_mem _
    rw [hP_fin]
    have h1 : C1.toFinset = (W.outerArc iu iv).toFinset ∪ P_int.toFinset := by
      ext x; simp [C1]
    have h2 : C2.toFinset = (W.outerArc iv iu).toFinset ∪ P_int.toFinset := by
      ext x; simp [C2]
    rw [h1, h2, ← Finset.inter_union_distrib_right, W.outerArc_inter hne]
  have hC_inter_graph : cycleGraph C1 hL1 ⊓ cycleGraph C2 hL2 = pathGraph P := by
    ext u v
    simp only [SimpleGraph.inf_adj, cycleGraph_adj_iff C1 hL1 hn1, cycleGraph_adj_iff C2 hL2 hn2,
      pathGraph_adj_iff hP_nodup]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
      by_cases h1 : i.val < d1
      · exfalso
        have he1 := (hC1_edge i).1 h1
        have he1a := (Prod.mk.inj he1).1
        have he1b := (Prod.mk.inj he1).2
        by_cases h2 : k.val < d2
        · have he2 := (hC2_edge k).1 h2
          have he2a := (Prod.mk.inj he2).1
          have he2b := (Prod.mk.inj he2).2
          rcases hi with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hk with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact harc_disj i.val h1 k.val h2 (congrArg Fin.val ((List.nodup_iff_injective_get.mp W.houter_nodup)
              (he1a.symm.trans (h1a.symm.trans (h2a.trans he2a)))))
          · exact houter_ccw_ne_cw _ _ (Prod.ext (he1a.symm.trans (h1a.symm.trans (h2a.trans he2b)))
              (he1b.symm.trans (h1b.symm.trans (h2b.trans he2a))))
          · exact houter_ccw_ne_cw _ _ (Prod.ext (he2a.symm.trans (h2a.symm.trans (h1a.trans he1b)))
              (he2b.symm.trans (h2b.symm.trans (h1b.trans he1a))))
          · exact harc_disj i.val h1 k.val h2 (congrArg Fin.val ((List.nodup_iff_injective_get.mp W.houter_nodup)
              (he1a.symm.trans (h1b.symm.trans (h2b.trans he2a)))))
        · have he2 := (hC2_edge k).2 (by omega)
          have he2a := (Prod.mk.inj he2).1
          have he2b := (Prod.mk.inj he2).2
          rcases hi with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hk with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact (hP_no_outer_edge (k.val - d2) (by omega) _).1
              (Prod.ext (he2a.symm.trans (h2a.symm.trans (h1a.trans he1a)))
                (he2b.symm.trans (h2b.symm.trans (h1b.trans he1b))))
          · exact (hP_no_outer_edge (k.val - d2) (by omega) _).2
              (Prod.ext (he2a.symm.trans (h2b.symm.trans (h1b.trans he1b)))
                (he2b.symm.trans (h2a.symm.trans (h1a.trans he1a))))
          · exact (hP_no_outer_edge (k.val - d2) (by omega) _).2
              (Prod.ext (he2a.symm.trans (h2a.symm.trans (h1a.trans he1b)))
                (he2b.symm.trans (h2b.symm.trans (h1b.trans he1a))))
          · exact (hP_no_outer_edge (k.val - d2) (by omega) _).1
              (Prod.ext (he2a.symm.trans (h2b.symm.trans (h1b.trans he1a)))
                (he2b.symm.trans (h2a.symm.trans (h1a.trans he1b))))
      · have he1 := (hC1_edge i).2 (by omega)
        refine ⟨P.length - 2 - (i.val - d1), by omega, ?_⟩
        have hidx : P[P.length - 2 - (i.val - d1) + 1]'(by omega) = P[P.length - 1 - (i.val - d1)]'(by omega) := by
          congr 1; omega
        rcases hi with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · right
          exact ⟨h1a.trans ((Prod.mk.inj he1).1.trans hidx.symm), h1b.trans (Prod.mk.inj he1).2⟩
        · left
          exact ⟨h1a.trans (Prod.mk.inj he1).2, h1b.trans ((Prod.mk.inj he1).1.trans hidx.symm)⟩
    · rintro ⟨r, hr, h⟩
      let i : Fin C1.length := ⟨d1 + (P.length - 2 - r), by omega⟩
      let k : Fin C2.length := ⟨d2 + r, by omega⟩
      have he1 := (hC1_edge i).2 (by simp [i])
      have he2 := (hC2_edge k).2 (by simp [k])
      have hival : i.val - d1 = P.length - 2 - r := by dsimp [i]; omega
      have hkval : k.val - d2 = r := by dsimp [k]; omega
      have hi1 : C1.get i = P[r + 1]'hr :=
        (Prod.mk.inj he1).1.trans (by congr 1; omega)
      have hi2 : C1.get (cycNext hL1 i) = P[r]'(by omega) :=
        (Prod.mk.inj he1).2.trans (by congr 1; omega)
      have hk1 : C2.get k = P[r]'(by omega) :=
        (Prod.mk.inj he2).1.trans (by congr 1)
      have hk2 : C2.get (cycNext hL2 k) = P[r + 1]'hr :=
        (Prod.mk.inj he2).2.trans (by congr 1; omega)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨i, Or.inr ⟨hi2.symm, hi1.symm⟩⟩, ⟨k, Or.inl ⟨hk1.symm, hk2.symm⟩⟩⟩
      · exact ⟨⟨i, Or.inl ⟨hi1.symm, hi2.symm⟩⟩, ⟨k, Or.inr ⟨hk2.symm, hk1.symm⟩⟩⟩
  let ex1 := W.extractInsideCycle C1 hL1 hn1 ha1 (by
    rcases hC1_has_outer with ⟨i, j, hij⟩
    exact ⟨i, j, congrArg Prod.fst hij, congrArg Prod.snd hij⟩)
  let ex2 := W.extractInsideCycle C2 hL2 hn2 ha2 (by
    rcases hC2_has_outer with ⟨k, j, hkj⟩
    exact ⟨k, j, congrArg Prod.fst hkj, congrArg Prod.snd hkj⟩)
  exact W.splitAlongTwoCycles P ex1 ex2 hC1_fwd hC2_fwd houter_cover
    hC1_no_outer_CW hC2_no_outer_CW hC1_C2_no_same hC1_has_outer hC2_has_outer
    hC_inter_verts hC_inter_graph

/-- Convenient specialization of `splitAlongPath` to a single proper chord `(outer[iu], outer[iv])`. -/
def WTriangulation.splitAlongChord
    (iu iv : Fin W.outerCycle.length) (hne : iu ≠ iv)
    (hadj : W.G.Adj (W.outerCycle.get iu) (W.outerCycle.get iv))
    (hn1 : cycNext W.houter_len iu ≠ iv)
    (hn2 : cycNext W.houter_len iv ≠ iu) :
    PathSplitResult W [W.outerCycle.get iu, W.outerCycle.get iv]
      (W.outerArc iu iv) (W.outerArc iv iu) := by
  have hnodup : ([W.outerCycle.get iu, W.outerCycle.get iv] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
    exact ⟨W.G.ne_of_adj hadj, by simp⟩
  have hres := W.splitAlongPath iu iv hne [W.outerCycle.get iu, W.outerCycle.get iv]
    (by simp) hnodup rfl rfl
    (fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact hadj)
    (fun k hk h1 h2 => by simp at hk h2; omega)
    (fun _ => ⟨hn1, hn2⟩)
  simpa [pathInterior] using hres

end SplitAlongPathWrapper

/-! ### `WTriangulation.peelOuterVertexFan`: CW Fan Sweep and Vertex Peeling -/

section PeelOuterVertexFan

variable (W : WTriangulation V)

/-- Packaged result of peeling a chordless outer vertex `v = W.outerCycle.get iv` and its CW fan
of `t ≥ 1` incident inner triangular faces `(v, e_k, e_{k+1})`. -/
structure FanPeelResult (iv : Fin W.outerCycle.length) where
  e_nodes : List V
  he_len : 2 ≤ e_nodes.length
  he_nodup : e_nodes.Nodup
  he_start : e_nodes[0]'(by omega) = W.outerCycle.get (cycPrev W.houter_len iv)
  he_end : e_nodes[e_nodes.length - 1]'(by omega) = W.outerCycle.get (cycNext W.houter_len iv)
  he_int_not_outer : ∀ (k : ℕ) (hk : k < e_nodes.length), 0 < k → k + 1 < e_nodes.length →
    e_nodes[k]'hk ∉ W.outerCycle
  he_spoke : ∀ (k : ℕ) (hk : k < e_nodes.length), W.G.Adj (W.outerCycle.get iv) (e_nodes[k]'hk)
  he_rim : ∀ (k : ℕ) (hk : k + 1 < e_nodes.length),
    W.G.Adj (e_nodes[k]'(by omega)) (e_nodes[k + 1]'hk)
  he_chordless : ∀ (a b : ℕ) (hb : b < e_nodes.length) (_hab : a + 2 ≤ b),
    ¬ W.G.Adj (e_nodes[a]'(by omega)) (e_nodes[b]'hb)
  he_all_nbrs : ∀ w : V, W.G.Adj (W.outerCycle.get iv) w ↔ w ∈ e_nodes
  fanFaces : Finset (Tri V)
  hfanFaces_mem : ∀ t : Tri V, t ∈ fanFaces ↔
    ∃ (k : ℕ) (hk : k + 1 < e_nodes.length),
      t.1 = {W.outerCycle.get iv, e_nodes[k]'(by omega), e_nodes[k + 1]'hk}
  T1 : WTriangulation V
  hT1_outer : T1.outerCycle =
    W.outerArc (cycNext W.houter_len iv) (cycPrev W.houter_len iv) ++ pathInterior e_nodes
  hT1_verts : T1.verts = W.verts.erase (W.outerCycle.get iv)
  hT1_G : T1.G = deleteVert W.G (W.outerCycle.get iv)
  hT1_faces_disj : Disjoint T1.innerFaces fanFaces
  hT1_faces_union : T1.innerFaces ∪ fanFaces = W.innerFaces
  hT1_lt : T1.numEdges < W.numEdges

private structure FanSweepData (iv : Fin W.outerCycle.length) where
  e_nodes : List V
  t : ℕ
  ht_pos : 1 ≤ t
  he_len_eq : e_nodes.length = t + 1
  he_len : 2 ≤ e_nodes.length
  he_nodup : e_nodes.Nodup
  he_start : e_nodes[0]'(by omega) = W.outerCycle.get (cycPrev W.houter_len iv)
  he_end : e_nodes[e_nodes.length - 1]'(by omega) = W.outerCycle.get (cycNext W.houter_len iv)
  he_int_not_outer : ∀ (k : ℕ) (hk : k < e_nodes.length), 0 < k → k + 1 < e_nodes.length →
    e_nodes[k]'hk ∉ W.outerCycle
  he_spoke : ∀ (k : ℕ) (hk : k < e_nodes.length), W.G.Adj (W.outerCycle.get iv) (e_nodes[k]'hk)
  he_rim : ∀ (k : ℕ) (hk : k + 1 < e_nodes.length),
    W.G.Adj (e_nodes[k]'(by omega)) (e_nodes[k + 1]'hk)
  he_chordless : ∀ (a b : ℕ) (hb : b < e_nodes.length) (_hab : a + 2 ≤ b),
    ¬ W.G.Adj (e_nodes[a]'(by omega)) (e_nodes[b]'hb)
  he_all_nbrs : ∀ w : V, W.G.Adj (W.outerCycle.get iv) w ↔ w ∈ e_nodes
  hip_ne_inxt : cycPrev W.houter_len iv ≠ cycNext W.houter_len iv
  fanDartAt : ℕ → GraphDart W.G
  hfanDart_src : ∀ k : ℕ, (fanDartAt k).1.1 = W.outerCycle.get iv
  hfanDart_0 : fanDartAt 0 = W.outerDartCW (cycPrev W.houter_len iv)
  hfanDart_t : fanDartAt t = W.outerDartCCW iv
  hfanDart_surj : ∀ d : GraphDart W.G, d.1.1 = W.outerCycle.get iv → ∃ k < t + 1, fanDartAt k = d
  hα_not_outer : ∀ k < t, ¬ W.isOuterDart (dartAlpha W.G (fanDartAt k))
  hφ_fan1 : ∀ k < t, W.emb.φ (dartAlpha W.G (fanDartAt k)) = fanDartAt (k + 1)
  hfan_tri : ∀ (k : ℕ) (hk : k < t),
    W.G.Adj (e_nodes[k]'(by omega)) (e_nodes[k + 1]'(by omega)) ∧
    (W.emb.φ (fanDartAt (k + 1))).1 = (e_nodes[k + 1]'(by omega), e_nodes[k]'(by omega)) ∧
    W.emb.φ (W.emb.φ (fanDartAt (k + 1))) = dartAlpha W.G (fanDartAt k) ∧
    (W.emb.triOfFaceDart (dartAlpha W.G (fanDartAt k))
      (W.inner_tri_of_not_outer (hα_not_outer k hk))).1 =
      {W.outerCycle.get iv, e_nodes[k]'(by omega), e_nodes[k + 1]'(by omega)}

private def peelFanSweep
    (hL4 : 4 ≤ W.outerCycle.length)
    (iv : Fin W.outerCycle.length)
    (hno_chord : ∀ j : Fin W.outerCycle.length,
      W.G.Adj (W.outerCycle.get iv) (W.outerCycle.get j) →
      j = cycPrev W.houter_len iv ∨ j = cycNext W.houter_len iv) :
    FanSweepData W iv := by
  let v := W.outerCycle.get iv
  let ip := cycPrev W.houter_len iv
  let inxt := cycNext W.houter_len iv
  let u_start := W.outerCycle.get ip
  let u_end := W.outerCycle.get inxt
  let d_start : GraphDart W.G := W.outerDartCW ip
  let d_end : GraphDart W.G := W.outerDartCCW iv
  have hd_start_val : d_start.1 = (v, u_start) := by
    change (W.outerCycle.get (cycNext W.houter_len (cycPrev W.houter_len iv)), W.outerCycle.get ip) = (v, u_start)
    rw [cycNext_cycPrev]
  have hd_end_val : d_end.1 = (v, u_end) := rfl
  have hd_start_src : d_start.1.1 = v := congrArg Prod.fst hd_start_val
  have hd_end_src : d_end.1.1 = v := rfl
  have hip_ne_inxt : ip ≠ inxt := by
    intro h
    have h1 := congrArg (cycNext W.houter_len) h
    rw [cycNext_cycPrev] at h1
    have hval := congrArg Fin.val h1
    simp only [cycNext, inxt] at hval
    have hiv := iv.isLt
    by_cases ha : iv.val + 1 < W.outerCycle.length
    · rw [Nat.mod_eq_of_lt ha] at hval
      by_cases hb : iv.val + 1 + 1 < W.outerCycle.length
      · rw [Nat.mod_eq_of_lt hb] at hval; omega
      · have : iv.val + 1 + 1 = W.outerCycle.length := by omega
        rw [this, Nat.mod_self] at hval; omega
    · have : iv.val + 1 = W.outerCycle.length := by omega
      rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hu_ne : u_start ≠ u_end := fun h => hip_ne_inxt ((List.nodup_iff_injective_get.mp W.houter_nodup) h)
  -- Key relation: `W.emb.σ d_start = d_end` (equivalently `W.emb.σ⁻¹ d_end = d_start`)!
  have hσ_start : W.emb.σ d_start = d_end := by
    have hφ := W.outer_φ_step iv
    change W.emb.σ⁻¹ (dartAlpha W.G (W.outerDartCW iv)) = d_start at hφ
    have hα : dartAlpha W.G (W.outerDartCW iv) = d_end := Subtype.ext rfl
    rw [hα] at hφ
    rw [← hφ, Perm.inv_def, Equiv.apply_symm_apply]
  -- Define `deg` as the minimal positive period of `W.emb.σ⁻¹` on `d_start`!
  classical
  have hex_per : ∃ n : ℕ, 0 < n ∧ (W.emb.σ⁻¹ ^ n) d_start = d_start := by
    have hfin := isOfFinOrder_of_finite W.emb.σ⁻¹
    refine ⟨orderOf W.emb.σ⁻¹, hfin.orderOf_pos, ?_⟩
    rw [pow_orderOf_eq_one]; rfl
  let deg := Nat.find hex_per
  have hdeg_pos : 0 < deg := (Nat.find_spec hex_per).1
  have hfanDart_deg : (W.emb.σ⁻¹ ^ deg) d_start = d_start := (Nat.find_spec hex_per).2
  have hdeg_min : ∀ n : ℕ, 0 < n → n < deg → (W.emb.σ⁻¹ ^ n) d_start ≠ d_start := fun n hn hlt =>
    fun h => Nat.find_min hex_per hlt ⟨hn, h⟩
  have hne_d : d_start ≠ d_end := fun h =>
    hu_ne (congrArg Prod.snd (hd_start_val.symm.trans ((congrArg Subtype.val h).trans hd_end_val)))
  have hdeg_ge2 : 2 ≤ deg := by
    by_contra hlt; push Not at hlt
    have h1 : deg = 1 := by omega
    rw [h1, pow_one] at hfanDart_deg
    have := congrArg W.emb.σ hfanDart_deg
    rw [Perm.inv_def, Equiv.apply_symm_apply, hσ_start] at this
    exact hne_d this
  let t := deg - 1
  have ht_pos : 1 ≤ t := by omega
  let fanDartAt : ℕ → GraphDart W.G := fun k => (W.emb.σ⁻¹ ^ k) d_start
  have hfanDart_src : ∀ k : ℕ, (fanDartAt k).1.1 = v := fun k => by
    induction k with
    | zero => exact hd_start_src
    | succ m ihm =>
      change ((W.emb.σ⁻¹ ^ (m + 1)) d_start).1.1 = v
      rw [pow_succ', Perm.mul_apply, W.emb.σ_inv_fst]; exact ihm
  have hfanDart_0 : fanDartAt 0 = d_start := rfl
  have hfanDart_t : fanDartAt t = d_end := by
    apply W.emb.σ⁻¹.injective
    have h1 : W.emb.σ⁻¹ (fanDartAt t) = fanDartAt deg := by
      change (W.emb.σ⁻¹ * W.emb.σ⁻¹ ^ t) d_start = (W.emb.σ⁻¹ ^ deg) d_start
      rw [← pow_succ', show t + 1 = deg by omega]
    rw [h1]; change (W.emb.σ⁻¹ ^ deg) d_start = W.emb.σ⁻¹ d_end
    rw [hfanDart_deg, ← hσ_start, Perm.inv_def, Equiv.symm_apply_apply]
  have hfanDart_inj : ∀ a b : ℕ, a < deg → b < deg → fanDartAt a = fanDartAt b → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    have hpow : (W.emb.σ⁻¹ ^ (b - a)) d_start = d_start := by
      apply (W.emb.σ⁻¹ ^ a).injective
      change ((W.emb.σ⁻¹ ^ a) * (W.emb.σ⁻¹ ^ (b - a))) d_start = (W.emb.σ⁻¹ ^ a) d_start
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      exact hab.symm
    exact hdeg_min (b - a) (by omega) (by omega) hpow
  have hfanDart_surj : ∀ d : GraphDart W.G, d.1.1 = v → ∃ k < deg, fanDartAt k = d := by
    intro d hd
    have hsc : W.emb.σ⁻¹.SameCycle d_start d :=
      Perm.sameCycle_inv.mpr (W.emb.σ_trans d_start d (hd_start_src.trans hd.symm))
    obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
    refine ⟨n % deg, Nat.mod_lt _ (by omega), ?_⟩
    have hmul : ∀ q : ℕ, (W.emb.σ⁻¹ ^ (deg * q)) d_start = d_start := by
      intro q; induction q with
      | zero => simp
      | succ m ihm =>
        rw [Nat.mul_succ, pow_add, Perm.mul_apply, hfanDart_deg, ihm]
    have hdiv : n = n % deg + deg * (n / deg) := by
      have := Nat.div_add_mod n deg; omega
    change (W.emb.σ⁻¹ ^ (n % deg)) d_start = (W.emb.σ⁻¹ ^ n) d_start
    conv_rhs => rw [hdiv, pow_add, Perm.mul_apply, hmul (n / deg)]
  -- Define `e_nodes = [e_0, e_1, ..., e_t]` where `e_k = (fanDartAt k).1.2`.
  let e_nodes : List V := (List.range deg).map (fun k => (fanDartAt k).1.2)
  have he_len_eq : e_nodes.length = deg := by simp [e_nodes]
  have he_len : 2 ≤ e_nodes.length := by omega
  have he_get : ∀ (k : ℕ) (hk : k < e_nodes.length), e_nodes[k]'hk = (fanDartAt k).1.2 := fun k hk => by
    simp [e_nodes]
  have he_nodup : e_nodes.Nodup := by
    unfold e_nodes
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    apply hfanDart_inj a b ha hb
    exact Subtype.ext (Prod.ext ((hfanDart_src a).trans (hfanDart_src b).symm) hab)
  have he_start : e_nodes[0]'(by omega) = u_start := by
    rw [he_get, hfanDart_0]; exact congrArg Prod.snd hd_start_val
  have he_end : e_nodes[e_nodes.length - 1]'(by omega) = u_end := by
    rw [he_get]; have : e_nodes.length - 1 = t := by omega
    rw [this, hfanDart_t]; rfl
  have he_spoke : ∀ (k : ℕ) (hk : k < e_nodes.length), W.G.Adj v (e_nodes[k]'hk) := fun k hk => by
    rw [he_get]
    have := (fanDartAt k).2
    rwa [hfanDart_src k] at this
  have he_all_nbrs : ∀ w : V, W.G.Adj v w ↔ w ∈ e_nodes := fun w => by
    constructor
    · intro hvw
      obtain ⟨k, hk, hfk⟩ := hfanDart_surj ⟨(v, w), hvw⟩ rfl
      exact List.mem_iff_getElem.mpr ⟨k, by omega, by rw [he_get, hfk]⟩
    · intro hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
      exact he_spoke k hk
  have he_int_not_outer : ∀ (k : ℕ) (hk : k < e_nodes.length), 0 < k → k + 1 < e_nodes.length →
      e_nodes[k]'hk ∉ W.outerCycle := by
    intro k hk h1 h2 hmem
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    have hvw : W.G.Adj v (W.outerCycle.get j) := hj ▸ he_spoke k hk
    rcases hno_chord j hvw with rfl | rfl
    · have h0 : e_nodes.get ⟨k, hk⟩ = e_nodes.get ⟨0, by omega⟩ := hj.symm.trans he_start.symm
      have h1' := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup) h0)
      dsimp at h1'; omega
    · have hl : e_nodes.get ⟨k, hk⟩ = e_nodes.get ⟨e_nodes.length - 1, by omega⟩ := hj.symm.trans he_end.symm
      have h1' := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup) hl)
      dsimp at h1'; omega
  -- For each `k < t`, `α(fanDartAt k) = (e_k, v)` is NOT an outer dart, and its `φ`-orbit is
  -- `{(e_k, v), (v, e_{k+1}), (e_{k+1}, e_k)}`!
  have hα_not_outer : ∀ (k : ℕ) (hk : k < t), ¬ W.isOuterDart (dartAlpha W.G (fanDartAt k)) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have heq : dartAlpha W.G (fanDartAt 0) = W.outerDartCCW ip := Subtype.ext (by
        change ((fanDartAt 0).1.2, (fanDartAt 0).1.1) = _
        rw [hfanDart_0, hd_start_val]; change (u_start, v) = (W.outerCycle.get ip, W.outerCycle.get (cycNext W.houter_len ip))
        rw [cycNext_cycPrev])
      rw [heq]; exact W.outerDartCCW_not_outer ip
    · rintro ⟨j, hj⟩
      have hsrc : (fanDartAt k).1.2 = W.outerCycle.get (cycNext W.houter_len j) :=
        congrArg (fun d : GraphDart W.G => d.1.1) hj
      have hmem : e_nodes[k]'(by omega) ∈ W.outerCycle := by
        rw [he_get, hsrc]; exact List.get_mem _ _
      exact he_int_not_outer k (by omega) (by omega) (by omega) hmem
  have hφ_fan1 : ∀ (k : ℕ) (hk : k < t), W.emb.φ (dartAlpha W.G (fanDartAt k)) = fanDartAt (k + 1) := fun k _ => by
    change W.emb.σ⁻¹ (dartAlpha W.G (dartAlpha W.G (fanDartAt k))) = (W.emb.σ⁻¹ ^ (k + 1)) d_start
    rw [dartAlpha_inv, pow_succ', Perm.mul_apply]
  have hfan_tri : ∀ (k : ℕ) (hk : k < t),
      W.G.Adj (e_nodes[k]'(by omega)) (e_nodes[k + 1]'(by omega)) ∧
      (W.emb.φ (fanDartAt (k + 1))).1 = (e_nodes[k + 1]'(by omega), e_nodes[k]'(by omega)) ∧
      W.emb.φ (W.emb.φ (fanDartAt (k + 1))) = dartAlpha W.G (fanDartAt k) ∧
      (W.emb.triOfFaceDart (dartAlpha W.G (fanDartAt k)) (W.inner_tri_of_not_outer (hα_not_outer k hk))).1 =
        {v, e_nodes[k]'(by omega), e_nodes[k + 1]'(by omega)} := by
    intro k hk
    let d := dartAlpha W.G (fanDartAt k)
    have hcard := W.inner_tri_of_not_outer (hα_not_outer k hk)
    have hp := W.emb.triFace_props d hcard
    have hd1 : d.1.1 = e_nodes[k]'(by omega) := by rw [he_get]; rfl
    have hd2 : d.1.2 = v := hfanDart_src k
    have hφd : W.emb.φ d = fanDartAt (k + 1) := hφ_fan1 k hk
    have hφd2 : (W.emb.φ d).1.2 = e_nodes[k + 1]'(by omega) := by rw [hφd, he_get]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h20 := hp.2.2.2.2.2.1
      rw [hφd2, hd1] at h20; exact (W.G.adj_comm _ _).mp h20
    · rw [← hφd, hp.2.2.2.2.2.2.2.1, hφd2, hd1]
    · rw [← hφd]; exact W.emb.φ_cube_eq_self d hcard
    · rw [W.emb.triOfFaceDart_eq_mkTri, hd1, hd2, hφd2]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have he_rim : ∀ (k : ℕ) (hk : k + 1 < e_nodes.length),
      W.G.Adj (e_nodes[k]'(by omega)) (e_nodes[k + 1]'hk) := fun k hk =>
    (hfan_tri k (by omega)).1
  -- Completely chordless `[e_0, ..., e_t]` from `W.hno_sep3` and `4 ≤ W.outerCycle.length`!
  have he_chordless : ∀ (a b : ℕ) (hb : b < e_nodes.length) (_hab : a + 2 ≤ b),
      ¬ W.G.Adj (e_nodes[a]'(by omega)) (e_nodes[b]'hb) := by
    intro a b hb hab hadj
    have hva : W.G.Adj v (e_nodes[a]'(by omega)) := he_spoke a (by omega)
    have hvb : W.G.Adj (e_nodes[b]'hb) v := (W.G.adj_comm _ _).mp (he_spoke b hb)
    have hne_out : ({v, e_nodes[a]'(by omega), e_nodes[b]'hb} : Finset V) ≠ W.outerCycle.toFinset := by
      intro heq
      have hc := congrArg Finset.card heq
      rw [List.toFinset_card_of_nodup W.houter_nodup] at hc
      have hle3 : ({v, e_nodes[a]'(by omega), e_nodes[b]'hb} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      omega
    obtain ⟨d, hnot, hverts⟩ := W.hno_sep3 v (e_nodes[a]'(by omega)) (e_nodes[b]'hb) hva hadj hvb hne_out
    have hnd : ¬ W.isOuterDart d := fun ⟨i, hi⟩ => hnot i (congrArg Subtype.val hi)
    have hcard := W.inner_tri_of_not_outer hnd
    have hv_in : v ∈ (orbitSet W.emb.φ d).image (fun u => u.1.1) := by rw [hverts]; simp
    obtain ⟨x, hx_orb, hx_src⟩ := Finset.mem_image.mp hv_in
    have hx_nd : ¬ W.isOuterDart x := fun ho =>
      hnd ((W.isOuterDart_iff_sameCycle d).mpr ((W.isOuterDart_iff_sameCycle x).mp ho |>.trans (mem_orbitSet.mp hx_orb).symm))
    have hx_verts : (orbitSet W.emb.φ x).image (fun u => u.1.1) = {v, e_nodes[a]'(by omega), e_nodes[b]'hb} := by
      have : orbitSet W.emb.φ x = orbitSet W.emb.φ d := by
        ext u; simp only [mem_orbitSet]
        exact ⟨fun h => (mem_orbitSet.mp hx_orb).trans h, fun h => (mem_orbitSet.mp hx_orb).symm.trans h⟩
      rw [this, hverts]
    have hxp := W.emb.triFace_props x (W.inner_tri_of_not_outer hx_nd)
    -- `x = (v, y)` and `φ⁻¹ x = φ(φ x) = (z, v)`, where `{y, z} = {e_a, e_b}`, and `σ⁻¹(v, z) = (v, y)`!
    let y := x.1.2
    let z := (W.emb.φ x).1.2
    have hcube := W.emb.φ_cube_eq_self x (W.inner_tri_of_not_outer hx_nd)
    have htri_eq : ({v, y, z} : Finset V) = {v, e_nodes[a]'(by omega), e_nodes[b]'hb} := by
      have h1 := W.emb.triOfFaceDart_eq_mkTri x (W.inner_tri_of_not_outer hx_nd)
      change (orbitSet W.emb.φ x).image (fun u => u.1.1) = {x.1.1, x.1.2, (W.emb.φ x).1.2} at h1
      rw [hx_src] at h1; exact h1.symm.trans hx_verts
    have hy_mem : y ∈ ({v, e_nodes[a]'(by omega), e_nodes[b]'hb} : Finset V) := htri_eq ▸ by simp
    have hz_mem : z ∈ ({v, e_nodes[a]'(by omega), e_nodes[b]'hb} : Finset V) := htri_eq ▸ by simp
    have hyv : y ≠ v := (W.G.ne_of_adj (hx_src ▸ x.2)).symm
    have hzv : z ≠ v := (hx_src ▸ hxp.2.1).symm
    have hyz : y ≠ z := hxp.2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, hyv, hzv, false_or] at hy_mem hz_mem
    -- `W.emb.φ (W.emb.φ x) = (z, v)`, and `W.emb.φ (z, v) = x = (v, y)`!
    have hφ2_val : (W.emb.φ (W.emb.φ x)).1 = (z, v) := by rw [hxp.2.2.2.2.2.2.2.1, hx_src]
    have hσ_step : W.emb.σ⁻¹ (dartAlpha W.G (W.emb.φ (W.emb.φ x))) = x := by
      change W.emb.φ (W.emb.φ (W.emb.φ x)) = x; exact hcube
    have hαφ2_val : (dartAlpha W.G (W.emb.φ (W.emb.φ x))).1 = (v, z) := by
      change ((W.emb.φ (W.emb.φ x)).1.2, (W.emb.φ (W.emb.φ x)).1.1) = (v, z); rw [hφ2_val]
    -- Identify `x` and `dartAlpha (φ (φ x))` with `fanDartAt a` and `fanDartAt b`!
    rcases hy_mem with hy | hy <;> rcases hz_mem with hz | hz
    · exact hyz (hy.trans hz.symm)
    · -- `y = e_a`, `z = e_b` → `σ⁻¹(fanDartAt b) = fanDartAt a`!
      have hx_eq : x = fanDartAt a := Subtype.ext (Prod.ext (hx_src.trans (hfanDart_src a).symm) (hy.trans (he_get a (by omega))))
      have hz_eq : dartAlpha W.G (W.emb.φ (W.emb.φ x)) = fanDartAt b :=
        Subtype.ext (hαφ2_val.trans (Prod.ext (hfanDart_src b).symm (hz.trans (he_get b hb))))
      rw [hz_eq, hx_eq] at hσ_step
      have h1 : fanDartAt (b + 1) = fanDartAt a := by
        change (W.emb.σ⁻¹ ^ (b + 1)) d_start = fanDartAt a
        rw [pow_succ', Perm.mul_apply]; exact hσ_step
      by_cases hbt : b < t
      · have := hfanDart_inj (b + 1) a (by omega) (by omega) h1; omega
      · -- `b = t`, so `b + 1 = deg`, `fanDartAt deg = d_start`, `a = 0`!
        -- Then `W.emb.φ (W.emb.φ x) = dartAlpha d_end = outerDartCW iv`, contradicting `¬ isOuterDart`!
        have hb_eq : b = t := by omega
        have hφ2_out : W.isOuterDart (W.emb.φ (W.emb.φ x)) := by
          refine ⟨iv, ?_⟩
          apply (dartAlpha W.G).injective
          rw [hz_eq, hb_eq, hfanDart_t]; exact Subtype.ext rfl
        have : W.isOuterDart x := (W.isOuterDart_iff_sameCycle x).mpr
          ((W.isOuterDart_iff_sameCycle _).mp hφ2_out |>.trans ⟨1, hcube⟩)
        exact hx_nd this
    · -- `y = e_b`, `z = e_a` → `σ⁻¹(fanDartAt a) = fanDartAt b`, so `a + 1 = b`, contradicting `a + 2 ≤ b`!
      have hx_eq : x = fanDartAt b := Subtype.ext (Prod.ext (hx_src.trans (hfanDart_src b).symm) (hy.trans (he_get b hb)))
      have hz_eq : dartAlpha W.G (W.emb.φ (W.emb.φ x)) = fanDartAt a :=
        Subtype.ext (hαφ2_val.trans (Prod.ext (hfanDart_src a).symm (hz.trans (he_get a (by omega)))))
      rw [hz_eq, hx_eq] at hσ_step
      have h1 : fanDartAt (a + 1) = fanDartAt b := by
        change (W.emb.σ⁻¹ ^ (a + 1)) d_start = fanDartAt b
        rw [pow_succ', Perm.mul_apply]; exact hσ_step
      have := hfanDart_inj (a + 1) b (by omega) (by omega) h1
      omega
    · exact hyz (hy.trans hz.symm)
  exact
    { e_nodes := e_nodes
      t := t
      ht_pos := ht_pos
      he_len_eq := by omega
      he_len := he_len
      he_nodup := he_nodup
      he_start := he_start
      he_end := he_end
      he_int_not_outer := he_int_not_outer
      he_spoke := he_spoke
      he_rim := he_rim
      he_chordless := he_chordless
      he_all_nbrs := he_all_nbrs
      hip_ne_inxt := hip_ne_inxt
      fanDartAt := fanDartAt
      hfanDart_src := hfanDart_src
      hfanDart_0 := hfanDart_0
      hfanDart_t := hfanDart_t
      hfanDart_surj := fun d hd => by
        obtain ⟨k, hk, hfk⟩ := hfanDart_surj d hd
        exact ⟨k, by omega, hfk⟩
      hα_not_outer := hα_not_outer
      hφ_fan1 := hφ_fan1
      hfan_tri := hfan_tri }

/-- Peel a chordless outer vertex `v = W.outerCycle.get iv` (with `4 ≤ W.outerCycle.length`),
returning its exact CW neighbor sweep `e_nodes = [e_0, ..., e_t]` (`t ≥ 1`), its `t` incident
inner triangular faces, and the remaining W-triangulation `T1` on `W.verts.erase v`. -/
def WTriangulation.peelOuterVertexFan
    (hL4 : 4 ≤ W.outerCycle.length)
    (iv : Fin W.outerCycle.length)
    (hno_chord : ∀ j : Fin W.outerCycle.length,
      W.G.Adj (W.outerCycle.get iv) (W.outerCycle.get j) →
      j = cycPrev W.houter_len iv ∨ j = cycNext W.houter_len iv) :
    FanPeelResult W iv := by
  let v := W.outerCycle.get iv
  let ip := cycPrev W.houter_len iv
  let inxt := cycNext W.houter_len iv
  let u_start := W.outerCycle.get ip
  let u_end := W.outerCycle.get inxt
  obtain ⟨e_nodes, t, ht_pos, he_len_eq, he_len, he_nodup, he_start, he_end, he_int_not_outer,
    he_spoke, he_rim, he_chordless, he_all_nbrs, hip_ne_inxt, fanDartAt, hfanDart_src, hfanDart_0,
    hfanDart_t, hfanDart_surj, hα_not_outer, hφ_fan1, hfan_tri⟩ := peelFanSweep W hL4 iv hno_chord
  -- Now construct `C1 = W.outerArc inxt ip ++ pathInterior e_nodes` and extract `T1`!
  let C1 := W.outerArc inxt ip ++ pathInterior e_nodes
  have hd_arc : outerDist inxt ip = W.outerCycle.length - 2 := by
    have hsum : outerDist ip inxt + outerDist inxt ip = W.outerCycle.length :=
      outerDist_add_symm hip_ne_inxt
    have h2 : outerDist ip inxt = 2 := by
      have hiv := iv.isLt
      have h1 : (ip.val + 1) % W.outerCycle.length = iv.val := by
        have := cycNext_cycPrev W.houter_len iv; exact congrArg Fin.val this
      have h2' : (iv.val + 1) % W.outerCycle.length = inxt.val := rfl
      have hstep2 : (ip.val + 2) % W.outerCycle.length = inxt.val := by
        rw [show ip.val + 2 = (ip.val + 1) + 1 by omega, ← Nat.mod_add_mod, h1, h2']
      have hlt2 : 2 < W.outerCycle.length := by omega
      have hstep := outerDist_step_eq (by omega : 0 < W.outerCycle.length) ip inxt
      have hdl := outerDist_lt (by omega : 0 < W.outerCycle.length) ip inxt
      have hipv := ip.isLt
      by_cases ha : ip.val + outerDist ip inxt < W.outerCycle.length <;> by_cases hb : ip.val + 2 < W.outerCycle.length
      · rw [Nat.mod_eq_of_lt ha] at hstep; rw [Nat.mod_eq_of_lt hb] at hstep2; omega
      · rw [Nat.mod_eq_of_lt ha] at hstep
        have : ip.val + 2 = (ip.val + 2 - W.outerCycle.length) + W.outerCycle.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep2; omega
      · rw [Nat.mod_eq_of_lt hb] at hstep2
        have : ip.val + outerDist ip inxt = (ip.val + outerDist ip inxt - W.outerCycle.length) + W.outerCycle.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep; omega
      · have h1' : ip.val + outerDist ip inxt = (ip.val + outerDist ip inxt - W.outerCycle.length) + W.outerCycle.length := by omega
        have h2'' : ip.val + 2 = (ip.val + 2 - W.outerCycle.length) + W.outerCycle.length := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep
        rw [h2'', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep2; omega
    omega
  have hC1_len : C1.length = W.outerCycle.length - 2 + t := by
    simp only [C1, List.length_append, W.outerArc_length, hd_arc, pathInterior_length he_len, he_len_eq]; omega
  have hL1 : 3 ≤ C1.length := by omega
  have hC1_nodup : C1.Nodup := by
    refine List.nodup_append.mpr ⟨W.outerArc_nodup inxt ip, pathInterior_nodup he_nodup, ?_⟩
    intro x hx y hy hxy; subst hxy
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [pathInterior_getElem he_len m hm] at hx
    exact he_int_not_outer (m + 1) (by rw [pathInterior_length he_len] at hm; omega) (by omega)
      (by rw [pathInterior_length he_len] at hm; omega) (W.outerArc_subset_outer inxt ip _ hx)
  -- Element & directed-edge description of `C1`
  have hC1_arc : ∀ (m : ℕ) (hm : m ≤ W.outerCycle.length - 2),
      C1.get ⟨m, by omega⟩ =
        W.outerCycle.get ⟨(inxt.val + m) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ := fun m hm => by
    simp only [C1, List.get_eq_getElem]
    rw [List.getElem_append_left (by rw [W.outerArc_length, hd_arc]; omega), W.outerArc_getElem]
    rfl
  have hC1_rim : ∀ (r : ℕ) (hr : r ≤ t),
      C1.get ⟨(W.outerCycle.length - 2 + r) % C1.length, Nat.mod_lt _ (by omega)⟩ =
        e_nodes[r]'(by omega) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      have hidx : (⟨(W.outerCycle.length - 2 + 0) % C1.length, Nat.mod_lt _ (by omega)⟩ : Fin C1.length) =
          ⟨W.outerCycle.length - 2, by omega⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (show W.outerCycle.length - 2 < C1.length by omega)])
      rw [hidx, hC1_arc _ le_rfl, he_start]
      congr 1; apply Fin.ext; rw [← hd_arc]; exact outerDist_step_eq (by omega) inxt ip
    · by_cases hrt : r = t
      · rw [show (⟨(W.outerCycle.length - 2 + r) % C1.length, Nat.mod_lt _ (by omega)⟩ : Fin C1.length) =
            ⟨0, by omega⟩ from Fin.ext (by dsimp only; rw [hrt, ← hC1_len, Nat.mod_self])]
        rw [hC1_arc 0 (Nat.zero_le _)]
        have h1 : (⟨(inxt.val + 0) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ : Fin W.outerCycle.length) = inxt :=
          Fin.ext (by simp [Nat.mod_eq_of_lt inxt.isLt])
        rw [h1]
        have he_last : e_nodes[r]'(by omega) = e_nodes[e_nodes.length - 1]'(by omega) := by
          simp_rw [show r = e_nodes.length - 1 by omega]
        rw [he_last, he_end]
      · have hmod : (W.outerCycle.length - 2 + r) % C1.length = W.outerCycle.length - 2 + r :=
          Nat.mod_eq_of_lt (by omega)
        simp only [C1, List.get_eq_getElem, hmod]
        rw [List.getElem_append_right (by rw [W.outerArc_length, hd_arc]; omega)]
        rw [pathInterior_getElem he_len]
        simp_rw [show W.outerCycle.length - 2 + r - (W.outerArc inxt ip).length + 1 = r by
          rw [W.outerArc_length, hd_arc]; omega]
  have hC1_edge : ∀ i : Fin C1.length,
      (i.val < W.outerCycle.length - 2 →
        (C1.get i, C1.get (cycNext hL1 i)) =
          (W.outerCycle.get ⟨(inxt.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩,
           W.outerCycle.get (cycNext W.houter_len ⟨(inxt.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩))) ∧
      (W.outerCycle.length - 2 ≤ i.val →
        (C1.get i, C1.get (cycNext hL1 i)) =
          (e_nodes[i.val - (W.outerCycle.length - 2)]'(by omega),
           e_nodes[i.val - (W.outerCycle.length - 2) + 1]'(by omega))) := by
    intro i; constructor
    · intro hlt
      have h1 := hC1_arc i.val (by omega)
      have h2 := hC1_arc (i.val + 1) (by omega)
      have hni : cycNext hL1 i = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by simp [cycNext, Nat.mod_eq_of_lt (show i.val + 1 < C1.length by omega)])
      have hnj : cycNext W.houter_len ⟨(inxt.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ =
          ⟨(inxt.val + (i.val + 1)) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp only [cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc])
      rw [hni, hnj]; exact Prod.ext h1 h2
    · intro hge
      let r := i.val - (W.outerCycle.length - 2)
      have hi_eq : i = ⟨(W.outerCycle.length - 2 + r) % C1.length, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hni_eq : cycNext hL1 i = ⟨(W.outerCycle.length - 2 + (r + 1)) % C1.length, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp only [cycNext]; congr 1; omega)
      exact Prod.ext (by conv_lhs => rw [hi_eq]; exact hC1_rim r (by omega))
        (by conv_lhs => rw [hni_eq]; exact hC1_rim (r + 1) (by omega))
  have ha1 : ∀ i : Fin C1.length, W.G.Adj (C1.get i) (C1.get (cycNext hL1 i)) := fun i => by
    by_cases h : i.val < W.outerCycle.length - 2
    · have he := (hC1_edge i).1 h
      rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]; exact W.houter_adj _
    · have he := (hC1_edge i).2 (by omega)
      rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]; exact he_rim _ (by omega)
  have hex_edge : ∃ (i : Fin C1.length) (j : Fin W.outerCycle.length),
      C1.get i = W.outerCycle.get j ∧ C1.get (cycNext hL1 i) = W.outerCycle.get (cycNext W.houter_len j) := by
    have h0lt : (⟨0, by omega⟩ : Fin C1.length).val < W.outerCycle.length - 2 := by
      change 0 < W.outerCycle.length - 2; omega
    have he0 := (hC1_edge ⟨0, by omega⟩).1 h0lt
    exact ⟨⟨0, by omega⟩, ⟨(inxt.val + 0) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩,
      congrArg Prod.fst he0, congrArg Prod.snd he0⟩
  -- Define `isFanDart d` and prove `(¬ W.isOuterDart d ∧ ¬ isFanDart d) ↔ ex.res.isIntDart d`!
  let isFanDart : GraphDart W.G → Prop := fun d =>
    ∃ (k : ℕ) (hk : k < t),
      d = dartAlpha W.G (fanDartAt k) ∨
      d = fanDartAt (k + 1) ∨
      d = W.emb.φ (fanDartAt (k + 1))
  have hisFanDart_φ : ∀ d : GraphDart W.G, isFanDart (W.emb.φ d) ↔ isFanDart d := by
    have hdir : ∀ d : GraphDart W.G, isFanDart d → isFanDart (W.emb.φ d) := by
      rintro d ⟨k, hk, rfl | rfl | rfl⟩
      · exact ⟨k, hk, Or.inr (Or.inl (hφ_fan1 k hk))⟩
      · exact ⟨k, hk, Or.inr (Or.inr rfl)⟩
      · exact ⟨k, hk, Or.inl (hfan_tri k hk).2.2.1⟩
    intro d; constructor
    · intro h
      have h3 := hdir _ (hdir _ h)
      rcases h with ⟨k, hk, hcase⟩
      have hcard : (orbitSet W.emb.φ (W.emb.φ d)).card = 3 := by
        have hnd : ¬ W.isOuterDart (W.emb.φ d) := by
          rcases hcase with h' | h' | h'
          · rw [h']; exact hα_not_outer k hk
          · rw [h', ← hφ_fan1 k hk, W.isOuterDart_φ]; exact hα_not_outer k hk
          · rw [h', W.isOuterDart_φ, ← hφ_fan1 k hk, W.isOuterDart_φ]; exact hα_not_outer k hk
        exact W.inner_tri_of_not_outer hnd
      have hcube := W.emb.φ_cube_eq_self (W.emb.φ d) hcard
      have hd_eq : W.emb.φ (W.emb.φ (W.emb.φ d)) = d := W.emb.φ.injective hcube
      rwa [hd_eq] at h3
    · exact hdir d
  -- Note: every outer dart of `W` is EITHER incident to `v` (`ip` or `iv`) OR a CW dart of `C1`!
  have houter_split : ∀ j : Fin W.outerCycle.length,
      j = ip ∨ j = iv ∨
      ∃ i : Fin C1.length, i.val < W.outerCycle.length - 2 ∧
        (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) = (C1.get i, C1.get (cycNext hL1 i)) := by
    intro j
    by_cases h1 : j = ip
    · exact Or.inl h1
    · by_cases h2 : j = iv
      · exact Or.inr (Or.inl h2)
      · right; right
        let m := outerDist inxt j
        have hm_step : (inxt.val + m) % W.outerCycle.length = j.val := outerDist_step_eq (by omega) inxt j
        have hm_lt : m < W.outerCycle.length - 2 := by
          have hm_lt_n := outerDist_lt (by omega) inxt j
          by_contra hge; push Not at hge
          have hcases : m = W.outerCycle.length - 2 ∨ m = W.outerCycle.length - 1 := by omega
          rcases hcases with hm_eq | hm_eq
          · apply h1; apply Fin.ext
            rw [← hm_step, hm_eq, ← hd_arc]; exact outerDist_step_eq (by omega) inxt ip
          · apply h2; apply Fin.ext
            rw [← hm_step, hm_eq]
            have hinv := iv.isLt
            by_cases ha : iv.val + 1 < W.outerCycle.length
            · have hinxt : inxt.val = iv.val + 1 := Nat.mod_eq_of_lt ha
              rw [hinxt, show iv.val + 1 + (W.outerCycle.length - 1) = iv.val + W.outerCycle.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hinv]
            · have heq : iv.val + 1 = W.outerCycle.length := by omega
              have hinxt : inxt.val = 0 := by change (iv.val + 1) % W.outerCycle.length = 0; rw [heq, Nat.mod_self]
              rw [hinxt, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨⟨m, by omega⟩, hm_lt, ?_⟩
        rw [(hC1_edge ⟨m, by omega⟩).1 hm_lt]
        have hidx : (⟨(inxt.val + m) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ : Fin W.outerCycle.length) = j :=
          Fin.ext hm_step
        rw [hidx]
  -- Helper: `v ∉ C1`
  have hv_not_C1 : v ∉ C1 := by
    intro hmem
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    by_cases hlt : i.val < W.outerCycle.length - 2
    · have := congrArg Prod.fst ((hC1_edge i).1 hlt)
      rw [hi] at this
      have hfin := (List.nodup_iff_injective_get.mp W.houter_nodup) this
      have hval := congrArg Fin.val hfin
      dsimp at hval
      have hiv := iv.isLt
      by_cases ha : iv.val + 1 < W.outerCycle.length
      · have hinxt : inxt.val = iv.val + 1 := Nat.mod_eq_of_lt ha
        rw [hinxt] at hval
        by_cases hb : iv.val + 1 + i.val < W.outerCycle.length
        · rw [Nat.mod_eq_of_lt hb] at hval; omega
        · have : iv.val + 1 + i.val = (iv.val + 1 + i.val - W.outerCycle.length) + W.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · have heq : iv.val + 1 = W.outerCycle.length := by omega
        have hinxt : inxt.val = 0 := by change (iv.val + 1) % W.outerCycle.length = 0; rw [heq, Nat.mod_self]
        rw [hinxt, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · have h1 := (Prod.mk.inj ((hC1_edge i).2 (by omega))).1
      rw [hi] at h1
      have hsp := he_spoke (i.val - (W.outerCycle.length - 2)) (by omega)
      rw [← h1] at hsp
      exact W.G.loopless.irrefl v hsp
  -- Helper: `(e_k, e_{k+1})` is NEVER a CW outer dart and NEVER a `fanDart`!
  have hrim_not_outer_CW : ∀ (k : ℕ) (hk : k < t) (j : Fin W.outerCycle.length),
      (e_nodes[k]'(by omega), e_nodes[k + 1]'(by omega)) ≠
        (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) := by
    intro k hk j heq
    by_cases hk0 : 0 < k
    · have hfst : e_nodes[k]'(by omega) = W.outerCycle.get (cycNext W.houter_len j) := (Prod.mk.inj heq).1
      exact he_int_not_outer k (by omega) hk0 (by omega) (hfst ▸ List.get_mem _ _)
    · by_cases hk1 : k + 1 < t
      · have hsnd : e_nodes[k + 1]'(by omega) = W.outerCycle.get j := (Prod.mk.inj heq).2
        exact he_int_not_outer (k + 1) (by omega) (by omega) (by omega) (hsnd ▸ List.get_mem _ _)
      · -- `k = 0` and `t = 1`: `(u_start, u_end) = (outer[j+1], outer[j])`!
        have hk0' : k = 0 := by omega
        have ht1 : t = 1 := by omega
        subst hk0'
        have h1 : e_nodes[0]'(by omega) = u_start := he_start
        have h2 : e_nodes[1]'(by omega) = u_end := by convert he_end using 2; omega
        rw [h1, h2] at heq
        have hj1 : ip = cycNext W.houter_len j := (List.nodup_iff_injective_get.mp W.houter_nodup) (Prod.mk.inj heq).1
        have hj2 : inxt = j := (List.nodup_iff_injective_get.mp W.houter_nodup) (Prod.mk.inj heq).2
        have hstep := congrArg (cycNext W.houter_len) hj1
        rw [cycNext_cycPrev, ← hj2] at hstep
        -- `iv = cycNext (cycNext inxt) = cycNext (cycNext (cycNext iv))`, impossible since `4 ≤ W.outerCycle.length`!
        have h3 : (iv.val + 3) % W.outerCycle.length = iv.val := by
          have hval := congrArg Fin.val hstep
          simp only [cycNext, inxt] at hval
          rw [Nat.mod_add_mod, Nat.add_assoc ((iv.val + 1) % W.outerCycle.length) 1 1,
              Nat.mod_add_mod, show iv.val + 1 + (1 + 1) = iv.val + 3 by omega] at hval
          exact hval.symm
        have hiv := iv.isLt
        by_cases ha : iv.val + 3 < W.outerCycle.length
        · rw [Nat.mod_eq_of_lt ha] at h3; omega
        · have : iv.val + 3 = (iv.val + 3 - W.outerCycle.length) + W.outerCycle.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3; omega
  -- Apply `ex.res.isIntDart_unique` to `Q d := ¬ W.isOuterDart d ∧ ¬ isFanDart d`!
  let Q : GraphDart W.G → Prop := fun d => ¬ W.isOuterDart d ∧ ¬ isFanDart d
  have hQ_closed_α : ∀ d : GraphDart W.G,
      (∀ i : Fin C1.length, d.1 ≠ (C1.get i, C1.get (cycNext hL1 i)) ∧
                            d.1 ≠ (C1.get (cycNext hL1 i), C1.get i)) →
      (Q (dartAlpha W.G d) ↔ Q d) := by
    intro d hoff1
    have hα_of_out : ∀ x : GraphDart W.G, W.isOuterDart x →
        (∀ i : Fin C1.length, x.1 ≠ (C1.get i, C1.get (cycNext hL1 i)) ∧
                              x.1 ≠ (C1.get (cycNext hL1 i), C1.get i)) →
        isFanDart (dartAlpha W.G x) := by
      intro x ⟨j, hj⟩ hxoff
      rcases houter_split j with hj_ip | hj_iv | ⟨i, _, hij⟩
      · refine ⟨0, ht_pos, Or.inl ?_⟩
        rw [hj, hj_ip, hfanDart_0]
      · refine ⟨t - 1, by omega, Or.inr (Or.inl ?_)⟩
        rw [show t - 1 + 1 = t by omega, hfanDart_t, hj, hj_iv]
        exact Subtype.ext rfl
      · exfalso; apply (hxoff i).2
        have hval : x.1 = (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) := congrArg Subtype.val hj
        exact hval.trans (Prod.ext (congrArg Prod.snd hij) (congrArg Prod.fst hij))
    have hα_of_fan : ∀ x : GraphDart W.G, isFanDart x →
        (∀ i : Fin C1.length, x.1 ≠ (C1.get i, C1.get (cycNext hL1 i)) ∧
                              x.1 ≠ (C1.get (cycNext hL1 i), C1.get i)) →
        W.isOuterDart (dartAlpha W.G x) ∨ isFanDart (dartAlpha W.G x) := by
      intro x ⟨k, hk, hxcase⟩ hxoff
      rcases hxcase with rfl | rfl | rfl
      · rw [dartAlpha_inv]
        by_cases hk0 : k = 0
        · subst hk0; left; exact ⟨ip, hfanDart_0⟩
        · right; refine ⟨k - 1, by omega, Or.inr (Or.inl ?_)⟩; congr 1; omega
      · by_cases hkt : k + 1 = t
        · left; rw [hkt, hfanDart_t]; exact ⟨iv, Subtype.ext rfl⟩
        · right; exact ⟨k + 1, by omega, Or.inl rfl⟩
      · exfalso
        let i : Fin C1.length := ⟨W.outerCycle.length - 2 + k, by omega⟩
        apply (hxoff i).2
        rw [(hfan_tri k hk).2.1]
        have he := (hC1_edge i).2 (by simp [i])
        rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]
        exact Prod.ext
          (by simp_rw [show i.val - (W.outerCycle.length - 2) + 1 = k + 1 by simp [i]])
          (by simp_rw [show i.val - (W.outerCycle.length - 2) = k by simp [i]])
    have hoff1_α : ∀ i : Fin C1.length,
        (dartAlpha W.G d).1 ≠ (C1.get i, C1.get (cycNext hL1 i)) ∧
        (dartAlpha W.G d).1 ≠ (C1.get (cycNext hL1 i), C1.get i) := by
      intro i; constructor
      · intro h; exact (hoff1 i).2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      · intro h; exact (hoff1 i).1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    by_cases ho1 : W.isOuterDart d
    · have hf2 := hα_of_out d ho1 hoff1
      simp only [Q, ho1, hf2, not_true_eq_false, false_and, and_false]
    · by_cases hf1 : isFanDart d
      · rcases hα_of_fan d hf1 hoff1 with ho2 | hf2
        · simp only [Q, hf1, ho2, not_true_eq_false, false_and, and_false]
        · simp only [Q, hf1, hf2, not_true_eq_false, and_false]
      · have ho2 : ¬ W.isOuterDart (dartAlpha W.G d) := fun h => by
          have := hα_of_out (dartAlpha W.G d) h hoff1_α; rw [dartAlpha_inv] at this; exact hf1 this
        have hf2 : ¬ isFanDart (dartAlpha W.G d) := fun h => by
          rcases hα_of_fan (dartAlpha W.G d) h hoff1_α with h' | h'
          · rw [dartAlpha_inv] at h'; exact ho1 h'
          · rw [dartAlpha_inv] at h'; exact hf1 h'
        simp only [Q, ho1, hf1, ho2, hf2, not_false_eq_true, and_true]
  have hQ_int : ∀ i : Fin C1.length, Q ⟨(C1.get i, C1.get (cycNext hL1 i)), ha1 i⟩ := by
    intro i
    let d : GraphDart W.G := ⟨(C1.get i, C1.get (cycNext hL1 i)), ha1 i⟩
    change ¬ W.isOuterDart d ∧ ¬ isFanDart d
    refine ⟨?_, ?_⟩
    · by_cases hlt : i.val < W.outerCycle.length - 2
      · rintro ⟨j, hj⟩
        have h1 := (hC1_edge i).1 hlt
        have h2 : d.1 = (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) := congrArg Subtype.val hj
        exact W.outerDartCCW_not_outer _ ⟨j, Subtype.ext (h1.symm.trans h2)⟩
      · rintro ⟨j, hj⟩
        have h1 := (hC1_edge i).2 (by omega)
        have h2 : d.1 = (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) := congrArg Subtype.val hj
        exact hrim_not_outer_CW _ (by omega) j (h1.symm.trans h2)
    · rintro ⟨k, hk, hcase⟩
      rcases hcase with h' | h' | h'
      · have hv_eq : C1.get (cycNext hL1 i) = v := (congrArg (fun u : GraphDart W.G => u.1.2) h').trans (hfanDart_src k)
        exact hv_not_C1 (hv_eq ▸ List.get_mem _ _)
      · have hv_eq : C1.get i = v := (congrArg (fun u : GraphDart W.G => u.1.1) h').trans (hfanDart_src (k + 1))
        exact hv_not_C1 (hv_eq ▸ List.get_mem _ _)
      · have hval : d.1 = (e_nodes[k + 1]'(by omega), e_nodes[k]'(by omega)) :=
          (congrArg Subtype.val h').trans (hfan_tri k hk).2.1
        by_cases hlt : i.val < W.outerCycle.length - 2
        · have h1 := (hC1_edge i).1 hlt
          have h2 := hval.symm.trans h1
          exact hrim_not_outer_CW k hk _ (Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2))
        · have h1 := (hC1_edge i).2 (by omega)
          have h2 := h1.symm.trans hval
          have h1' := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
            (congrArg Prod.fst h2 : e_nodes.get ⟨i.val - (W.outerCycle.length - 2), by omega⟩ = e_nodes.get ⟨k + 1, by omega⟩))
          have h2' := congrArg Fin.val ((List.nodup_iff_injective_get.mp he_nodup)
            (congrArg Prod.snd h2 : e_nodes.get ⟨i.val - (W.outerCycle.length - 2) + 1, by omega⟩ = e_nodes.get ⟨k, by omega⟩))
          dsimp at h1' h2'; omega
  have hQ_ext : ∀ i : Fin C1.length, ¬ Q ⟨(C1.get (cycNext hL1 i), C1.get i), (W.G.adj_comm _ _).mp (ha1 i)⟩ := by
    intro i
    let d : GraphDart W.G := ⟨(C1.get (cycNext hL1 i), C1.get i), (W.G.adj_comm _ _).mp (ha1 i)⟩
    change ¬ (¬ W.isOuterDart d ∧ ¬ isFanDart d)
    by_cases hlt : i.val < W.outerCycle.length - 2
    · have h1 := (hC1_edge i).1 hlt
      have ho : W.isOuterDart d :=
        ⟨⟨(inxt.val + i.val) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩,
         Subtype.ext (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1))⟩
      exact fun h => h.1 ho
    · have h1 := (hC1_edge i).2 (by omega)
      have hf : isFanDart d := by
        let k := i.val - (W.outerCycle.length - 2)
        refine ⟨k, by omega, Or.inr (Or.inr ?_)⟩
        apply Subtype.ext
        rw [(hfan_tri k (by omega)).2.1]
        exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
      exact fun h => h.2 hf
  let ex := W.extractInsideCycle C1 hL1 hC1_nodup ha1 hex_edge
  have hQ_eq : ∀ d : GraphDart W.G, Q d ↔ ex.res.isIntDart d :=
    ex.res.isIntDart_unique Q (fun d => by simp only [Q, W.isOuterDart_φ, hisFanDart_φ])
      hQ_closed_α hQ_int hQ_ext
  -- Build `fanFaces`
  let fanFaces : Finset (Tri V) := by
    classical
    exact (Finset.range t).attach.image (fun ⟨k, hk⟩ =>
      W.emb.triOfFaceDart (dartAlpha W.G (fanDartAt k))
        (W.inner_tri_of_not_outer (hα_not_outer k (Finset.mem_range.mp hk))))
  have hfanFaces_mem : ∀ tr : Tri V, tr ∈ fanFaces ↔
      ∃ (k : ℕ) (hk : k + 1 < e_nodes.length),
        tr.1 = {v, e_nodes[k]'(by omega), e_nodes[k + 1]'hk} := by
    intro tr
    classical
    simp only [fanFaces, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, by omega, (hfan_tri k hk).2.2.2⟩
    · rintro ⟨k, hk, htr⟩
      exact ⟨k, by omega, Subtype.ext ((hfan_tri k (by omega)).2.2.2.trans htr.symm)⟩
  -- Prove `T1.G = deleteVert W.G v`
  have hT1_G : ex.W_in.G = deleteVert W.G v := by
    ext x y
    rw [ex.hW_in_G, ex.res.hG_int_adj_iff]
    simp only [deleteVert]
    constructor
    · rintro (⟨hxy, hint⟩ | ⟨i, rfl, rfl⟩)
      · refine ⟨hxy, ?_, ?_⟩
        · rintro rfl
          obtain ⟨k, hk, hfk⟩ := hfanDart_surj ⟨(v, y), hxy⟩ rfl
          have hq := (hQ_eq _).mpr hint
          by_cases hk0 : k = 0
          · subst hk0; exact hq.1 ⟨ip, hfk.symm.trans hfanDart_0⟩
          · exact hq.2 ⟨k - 1, by omega, Or.inr (Or.inl (by rw [← hfk]; congr 1; omega))⟩
        · rintro rfl
          obtain ⟨k, hk, hfk⟩ := hfanDart_surj ⟨(v, x), (W.G.adj_comm _ _).mp hxy⟩ rfl
          have hq := (hQ_eq _).mpr hint
          by_cases hkt : k = t
          · subst hkt; exact hq.1 ⟨iv, Subtype.ext (by
              have h1 := congrArg (fun d : GraphDart W.G => (d.1.2, d.1.1)) (hfk.symm.trans hfanDart_t)
              exact h1)⟩
          · exact hq.2 ⟨k, by omega, Or.inl (by apply (dartAlpha W.G).injective; rw [dartAlpha_inv]; exact hfk.symm)⟩
      · exact ⟨(W.G.adj_comm _ _).mp (ha1 i), fun h => hv_not_C1 (h ▸ List.get_mem _ _),
               fun h => hv_not_C1 (h ▸ List.get_mem _ _)⟩
    · rintro ⟨hxy, hxv, hyv⟩
      let d1 : GraphDart W.G := ⟨(x, y), hxy⟩
      by_cases ho1 : W.isOuterDart d1
      · rcases ho1 with ⟨j, hj⟩
        rcases houter_split j with hj_ip | hj_iv | ⟨i, _, hij⟩
        · exfalso; apply hxv
          have := congrArg (fun d : GraphDart W.G => d.1.1) hj
          rw [hj_ip, ← hfanDart_0] at this; exact this.trans (hfanDart_src 0)
        · exfalso; apply hyv
          have := congrArg (fun d : GraphDart W.G => d.1.2) hj
          rw [hj_iv] at this; exact this
        · exact Or.inr ⟨i, (congrArg (fun d : GraphDart W.G => d.1.1) hj).trans (congrArg Prod.snd hij),
            (congrArg (fun d : GraphDart W.G => d.1.2) hj).trans (congrArg Prod.fst hij)⟩
      · by_cases hf1 : isFanDart d1
        · rcases hf1 with ⟨k, hk, hcase⟩
          rcases hcase with h' | h' | h'
          · exfalso; exact hyv ((congrArg (fun u : GraphDart W.G => u.1.2) h').trans (hfanDart_src k))
          · exfalso; exact hxv ((congrArg (fun u : GraphDart W.G => u.1.1) h').trans (hfanDart_src (k + 1)))
          · let i : Fin C1.length := ⟨W.outerCycle.length - 2 + k, by omega⟩
            have hval : (x, y) = (e_nodes[k + 1]'(by omega), e_nodes[k]'(by omega)) :=
              (congrArg Subtype.val h').trans (hfan_tri k hk).2.1
            have he := (hC1_edge i).2 (by simp [i])
            refine Or.inr ⟨i, ?_, ?_⟩
            · rw [(Prod.mk.inj he).2, (Prod.mk.inj hval).1]
              simp_rw [show i.val - (W.outerCycle.length - 2) + 1 = k + 1 by simp [i]]
            · rw [(Prod.mk.inj he).1, (Prod.mk.inj hval).2]
              simp_rw [show i.val - (W.outerCycle.length - 2) = k by simp [i]]
        · exact Or.inl ⟨hxy, (hQ_eq d1).mp ⟨ho1, hf1⟩⟩
  -- Prove `T1.verts = W.verts.erase v`
  have hT1_verts : ex.W_in.verts = W.verts.erase v := by
    apply Finset.Subset.antisymm
    · intro x hx
      refine Finset.mem_erase.mpr ⟨?_, ex.hverts_sub hx⟩
      rintro rfl
      rw [← ex.W_in.hact] at hx
      classical
      simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨w, hvw⟩
      rw [hT1_G] at hvw
      exact hvw.2.1 rfl
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxv, hxW⟩
      -- If `x ∈ C1`, then `x ∈ T1.verts`; otherwise `x ∉ C1` and `x ≠ v`
      by_cases hxC : x ∈ C1
      · have := ex.W_in.outerCycle_subset_verts; rw [ex.hW_in_outer] at this
        exact this (List.mem_toFinset.mpr hxC)
      · rw [← W.hact] at hxW
        classical
        simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hxW
        rcases hxW with ⟨w, hxw⟩
        by_cases hwv : w = v
        · rw [hwv] at hxw
          have hxm : x ∈ e_nodes := (he_all_nbrs x).mp ((W.G.adj_comm _ _).mp hxw)
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxm
          exfalso; apply hxC
          have := hC1_rim k (by omega)
          rw [← this]; exact List.get_mem _ _
        · rw [← ex.W_in.hact]
          simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨w, by rw [hT1_G]; exact ⟨hxw, hxv, hwv⟩⟩
  -- Prove `Disjoint T1.innerFaces fanFaces` and `T1.innerFaces ∪ fanFaces = W.innerFaces`
  have hT1_faces_disj : Disjoint ex.W_in.innerFaces fanFaces := by
    rw [Finset.disjoint_left]
    intro tr ht1 htf
    rcases (hfanFaces_mem tr).mp htf with ⟨k, hk, htr⟩
    have hv_in : v ∈ ex.W_in.verts := ex.W_in.innerFace_subset_verts ht1 (by rw [htr]; simp)
    rw [hT1_verts] at hv_in
    exact (Finset.mem_erase.mp hv_in).1 rfl
  have hT1_faces_union : ex.W_in.innerFaces ∪ fanFaces = W.innerFaces := by
    apply Finset.Subset.antisymm
    · refine Finset.union_subset ex.hfaces_sub ?_
      intro tr htf
      classical
      simp only [fanFaces, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range] at htf
      rcases htf with ⟨k, hk, rfl⟩
      exact (W.mem_innerFaces_iff _).mpr ⟨dartAlpha W.G (fanDartAt k), hα_not_outer k hk, rfl⟩
    · intro tr ht
      rcases (W.mem_innerFaces_iff tr).mp ht with ⟨d, hnd, rfl⟩
      rw [Finset.mem_union]
      by_cases hf : isFanDart d
      · right
        rcases hf with ⟨k, hk, hcase⟩
        have hsc : W.emb.φ.SameCycle d (dartAlpha W.G (fanDartAt k)) := by
          rcases hcase with rfl | rfl | rfl
          · exact Perm.SameCycle.rfl
          · exact (Perm.SameCycle.symm ⟨1, hφ_fan1 k hk⟩)
          · exact ⟨1, (hfan_tri k hk).2.2.1⟩
        have htri_eq := W.emb.triOfFaceDart_sameCycle (W.inner_tri_of_not_outer hnd)
          (W.inner_tri_of_not_outer (hα_not_outer k hk)) hsc
        rw [htri_eq, hfanFaces_mem]
        exact ⟨k, by omega, (hfan_tri k hk).2.2.2⟩
      · left
        exact (ex.hfaces_iff _).mpr ⟨d, hnd, (hQ_eq d).mp ⟨hnd, hf⟩, rfl⟩
  have hT1_lt : ex.W_in.numEdges < W.numEdges :=
    ex.hlt_of_ext_vert v (W.outerCycle_subset_verts (List.mem_toFinset.mpr (List.get_mem _ _)))
      (by rw [hT1_verts]; exact Finset.notMem_erase v W.verts)
  exact
    { e_nodes := e_nodes
      he_len := he_len
      he_nodup := he_nodup
      he_start := he_start
      he_end := he_end
      he_int_not_outer := he_int_not_outer
      he_spoke := he_spoke
      he_rim := he_rim
      he_chordless := he_chordless
      he_all_nbrs := he_all_nbrs
      fanFaces := fanFaces
      hfanFaces_mem := hfanFaces_mem
      T1 := ex.W_in
      hT1_outer := ex.hW_in_outer
      hT1_verts := hT1_verts
      hT1_G := hT1_G
      hT1_faces_disj := hT1_faces_disj
      hT1_faces_union := hT1_faces_union
      hT1_lt := hT1_lt }

end PeelOuterVertexFan

end

end OuterplanarPartition
