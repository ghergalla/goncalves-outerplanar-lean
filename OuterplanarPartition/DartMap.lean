import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Combinatorial Maps on Darts: Permutation Orbits, Euler's Inequality, and Bridge–Face Duality

This module develops the purely combinatorial foundation for finite genus-0 maps:
1. Orbit counting `numOrbits π` for permutations `π : Equiv.Perm D`, and the
   **Single Transposition Lemma** (`perm_mul_swap_split`, `perm_mul_swap_merge`).
2. `DartMap D`: a finite dart set with fixed-point-free involution `α`, vertex rotation `σ`,
   and face permutation `φ = σ⁻¹ * α`.
3. `DartMap.dual` (`α, φ`), `DartMap.mirror` (`α, σ⁻¹`), and `DartMap.deleteEdge d` (excising
   edge `{d, α d}` via two transpositions on `σ` and `φ`).
4. **Euler's Genus Inequality** (`DartMap.euler_ineq`): for EVERY finite combinatorial map,
   `|V| - |E| + |F| ≤ 2 C`.
5. **Submap Genus-0 Closure** (`DartMap.IsGenusZero.deleteEdge`): deleting an edge from a
   genus-0 map preserves genus 0.
6. **Exact Bridge–Face Duality** (`DartMap.IsGenusZero.sameCycle_φ_iff_separates`): in a genus-0
   map, edge `{d, α d}` disconnects its component iff `d` and `α d` lie in the same `φ`-orbit.
-/

namespace OuterplanarPartition

open Equiv

section PermOrbits

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The orbit (cycle set) of `x` under permutation `π`. -/
noncomputable def orbitSet (π : Perm D) (x : D) : Finset D :=
  by classical exact Finset.univ.filter (fun y => π.SameCycle x y)

/-- Number of orbits (cycles, including fixed points) of permutation `π`. -/
noncomputable def numOrbits (π : Perm D) : ℕ :=
  by classical exact (Finset.univ.image (orbitSet π)).card

lemma mem_orbitSet {π : Perm D} {x y : D} : y ∈ orbitSet π x ↔ π.SameCycle x y := by
  classical simp [orbitSet]

lemma mem_orbitSet_self (π : Perm D) (x : D) : x ∈ orbitSet π x :=
  mem_orbitSet.mpr Perm.SameCycle.rfl

lemma orbitSet_eq_iff {π : Perm D} {x y : D} :
    orbitSet π x = orbitSet π y ↔ π.SameCycle x y := by
  constructor
  · intro h
    have : y ∈ orbitSet π x := h ▸ mem_orbitSet_self π y
    exact mem_orbitSet.mp this
  · intro h
    ext z
    simp only [mem_orbitSet]
    exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩

lemma orbitSet_inv (π : Perm D) (x : D) : orbitSet π⁻¹ x = orbitSet π x := by
  ext y; simp [mem_orbitSet, Perm.sameCycle_inv]

lemma numOrbits_inv (π : Perm D) : numOrbits π⁻¹ = numOrbits π := by
  classical
  have hfun : orbitSet π⁻¹ = orbitSet π := funext (orbitSet_inv π)
  simp [numOrbits, hfun]

/-- Helper: injectivity of `Finset.image f` for an injective function `f`. -/
lemma finset_image_injective {α β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f) :
    Function.Injective (fun s : Finset α => s.image f) := by
  intro s₁ s₂ h
  dsimp only at h
  ext x
  constructor
  · intro hx
    have hmem : f x ∈ s₂.image f := by rw [← h]; exact Finset.mem_image_of_mem f hx
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
    exact hf hyx ▸ hy
  · intro hx
    have hmem : f x ∈ s₁.image f := by rw [h]; exact Finset.mem_image_of_mem f hx
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
    exact hf hyx ▸ hy

lemma numOrbits_conj (g π : Perm D) : numOrbits (g * π * g⁻¹) = numOrbits π := by
  classical
  simp only [numOrbits]
  let img : Finset D → Finset D := fun s => s.image g
  have himg_inj : Function.Injective img := finset_image_injective g.injective
  have horb_img : ∀ x : D, orbitSet (g * π * g⁻¹) (g x) = img (orbitSet π x) := fun x => by
    ext y
    simp only [img, Finset.mem_image, mem_orbitSet]
    constructor
    · intro hy
      rw [Perm.sameCycle_conj] at hy
      exact ⟨g⁻¹ y, by simpa using hy, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      rw [Perm.sameCycle_conj]; simpa using hz
  have hmap : Finset.univ.image (orbitSet (g * π * g⁻¹)) =
      (Finset.univ.image (orbitSet π)).image img := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨orbitSet π (g⁻¹ x), ⟨g⁻¹ x, rfl⟩, by simpa using (horb_img (g⁻¹ x)).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨g x, horb_img x⟩
  rw [hmap, Finset.card_image_of_injective _ himg_inj]

lemma numOrbits_permCongr {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (e : D₁ ≃ D₂) (π : Perm D₁) :
    numOrbits (e.permCongr π) = numOrbits π := by
  classical
  simp only [numOrbits]
  let img : Finset D₁ → Finset D₂ := fun s => s.image e
  have himg_inj : Function.Injective img := finset_image_injective e.injective
  have hpow_nat : ∀ (π₀ : Perm D₁) (m : ℕ) (a : D₁), ((e.permCongr π₀) ^ m) (e a) = e ((π₀ ^ m) a) := by
    intro π₀ m a
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      simp [Equiv.permCongr_apply]
  have hpow : ∀ (m : ℤ) (a : D₁), ((e.permCongr π) ^ m) (e a) = e ((π ^ m) a) := by
    intro m a
    cases m with
    | ofNat n => simpa using hpow_nat π n a
    | negSucc n =>
      have hinv : (e.permCongr π)⁻¹ = e.permCongr π⁻¹ := by
        ext z; apply (e.permCongr π).injective; simp
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, hinv]
      exact hpow_nat π⁻¹ (n + 1) a
  have hsame : ∀ a b : D₁, (e.permCongr π).SameCycle (e a) (e b) ↔ π.SameCycle a b := by
    intro a b
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, e.injective (by simpa [hpow] using hk)⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hpow, hk]⟩
  have horb_img : ∀ x : D₁, orbitSet (e.permCongr π) (e x) = img (orbitSet π x) := fun x => by
    ext y
    simp only [img, Finset.mem_image, mem_orbitSet]
    constructor
    · intro hy
      exact ⟨e.symm y, (hsame x (e.symm y)).mp (by simpa using hy), by simp⟩
    · rintro ⟨a, ha, rfl⟩
      exact (hsame x a).mpr ha
  have hmap : Finset.univ.image (orbitSet (e.permCongr π)) =
      (Finset.univ.image (orbitSet π)).image img := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨orbitSet π (e.symm y), ⟨e.symm y, rfl⟩, by simpa using (horb_img (e.symm y)).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, horb_img x⟩
  rw [hmap, Finset.card_image_of_injective _ himg_inj]

lemma numOrbits_eq_zero_of_isEmpty [IsEmpty D] (π : Perm D) : numOrbits π = 0 := by
  classical
  simp [numOrbits, Finset.univ_eq_empty]

omit [Fintype D] in
/-- Algebraic inverse of excising `x` from `π`: `(swap x (π x) * π)⁻¹ = swap x (π⁻¹ x) * π⁻¹`. -/
lemma inv_swap_mul_eq (π : Perm D) (x : D) :
    (swap x (π x) * π)⁻¹ = swap x (π⁻¹ x) * π⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  ext z
  simp only [Perm.mul_apply, Perm.one_apply]
  by_cases h1 : z = x
  · subst h1; simp
  · by_cases h2 : z = π x
    · subst h2; simp
    · have hne1 : π⁻¹ z ≠ x := fun h => h2 (by simpa using congrArg (⇑π) h)
      have hne2 : π⁻¹ z ≠ π⁻¹ x := fun h => h1 (π⁻¹.injective h)
      rw [swap_apply_of_ne_of_ne hne1 hne2]; simp [swap_apply_of_ne_of_ne h1 h2]

/-- For a fixed-point-free involution `α`, `2 * numOrbits α = Fintype.card D`. -/
lemma two_mul_numOrbits_involution {α : Perm D} (hinv : ∀ d, α (α d) = d)
    (hnofix : ∀ d, α d ≠ d) : 2 * numOrbits α = Fintype.card D := by
  classical
  have horb : ∀ x : D, orbitSet α x = {x, α x} := by
    intro x
    ext y
    simp only [mem_orbitSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      have hpow : ∀ n : ℕ, (α ^ n) x = if n % 2 = 0 then x else α x := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply, ih]
          split_ifs with hm h1
          · omega
          · rfl
          · exact hinv x
          · omega
      rw [hpow] at hk
      split_ifs at hk
      · exact Or.inl hk.symm
      · exact Or.inr hk.symm
    · rintro (rfl | rfl)
      · exact Perm.SameCycle.rfl
      · exact ⟨1, by simp⟩
  have hcard : ∀ S ∈ Finset.univ.image (orbitSet α), S.card = 2 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩
    rw [horb x, Finset.card_pair (hnofix x).symm]
  have hdisj : ((Finset.univ.image (orbitSet α)) : Set (Finset D)).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨x₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    apply hne
    rw [orbitSet_eq_iff]
    exact (mem_orbitSet.mp hz1).trans (mem_orbitSet.mp hz2).symm
  have hbiUnion : (Finset.univ.image (orbitSet α)).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨orbitSet α x, ⟨x, rfl⟩, mem_orbitSet_self α x⟩
  have hsum := Finset.card_biUnion (s := Finset.univ.image (orbitSet α)) (t := id) (by
    intro a ha b hb hab; exact hdisj ha hb hab)
  rw [hbiUnion, Finset.card_univ] at hsum
  simp only [id_eq] at hsum
  rw [hsum, Finset.sum_const_nat (fun S hS => hcard S hS)]
  simp [numOrbits, mul_comm]

omit [Fintype D] in
/-- Helper: powers of `ψ = π * swap x y` follow `π` as long as they avoid `{x, y}`. -/
lemma mul_swap_pow_eq {π : Perm D} {x y : D} (z : D) :
    ∀ k : ℕ, (∀ i < k, (π ^ i) z ≠ x ∧ (π ^ i) z ≠ y) →
      ((π * swap x y) ^ k) z = (π ^ k) z := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply,
        ih (fun i hi => h i (by omega))]
    have hm := h m (by omega)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hm.1 hm.2]

/-- Single Transposition Lemma (Splitting direction):
If `x ≠ y` and `π.SameCycle x y`, then in `ψ := π * swap x y`:
- `x` and `y` lie in DIFFERENT cycles (`¬ ψ.SameCycle x y`),
- `orbitSet π x` splits into `orbitSet ψ x ∪ orbitSet ψ y`,
- every other orbit of `π` is unchanged,
- `numOrbits (π * swap x y) = numOrbits π + 1`. -/
theorem perm_mul_swap_split {π : Perm D} {x y : D} (hne : x ≠ y) (hsame : π.SameCycle x y) :
    let ψ := π * swap x y
    ¬ ψ.SameCycle x y ∧
    orbitSet π x = orbitSet ψ x ∪ orbitSet ψ y ∧
    (∀ z, ¬ π.SameCycle x z → orbitSet ψ z = orbitSet π z) ∧
    numOrbits ψ = numOrbits π + 1 := by
  classical
  intro ψ
  have hpos_yx : ∃ m : ℕ, 0 < m ∧ (π ^ m) y = x := by
    obtain ⟨k, hk⟩ := hsame.symm.exists_nat_pow_eq
    cases k with
    | zero => exact (hne hk.symm).elim
    | succ k' => exact ⟨k' + 1, Nat.succ_pos _, hk⟩
  have hpos_xy : ∃ n : ℕ, 0 < n ∧ (π ^ n) x = y := by
    obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
    cases k with
    | zero => exact (hne hk).elim
    | succ k' => exact ⟨k' + 1, Nat.succ_pos _, hk⟩
  let m := Nat.find hpos_yx
  let n := Nat.find hpos_xy
  have hm_spec : 0 < m ∧ (π ^ m) y = x := Nat.find_spec hpos_yx
  have hn_spec : 0 < n ∧ (π ^ n) x = y := Nat.find_spec hpos_xy
  have hm_min : ∀ i, 0 < i → i < m → (π ^ i) y ≠ x := fun i hi1 hi2 h =>
    Nat.find_min hpos_yx hi2 ⟨hi1, h⟩
  have hn_min : ∀ i, 0 < i → i < n → (π ^ i) x ≠ y := fun i hi1 hi2 h =>
    Nat.find_min hpos_xy hi2 ⟨hi1, h⟩
  have hm_no_y : ∀ i, 0 < i → i < m → (π ^ i) y ≠ y := by
    intro i hi1 hi2 hiy
    have : (π ^ (m - i)) y = x := by
      have := hm_spec.2
      rw [show m = (m - i) + i by omega, pow_add, Perm.mul_apply, hiy] at this
      exact this
    exact Nat.find_min hpos_yx (by omega : m - i < m) ⟨by omega, this⟩
  have hn_no_x : ∀ i, 0 < i → i < n → (π ^ i) x ≠ x := by
    intro i hi1 hi2 hix
    have : (π ^ (n - i)) x = y := by
      have := hn_spec.2
      rw [show n = (n - i) + i by omega, pow_add, Perm.mul_apply, hix] at this
      exact this
    exact Nat.find_min hpos_xy (by omega : n - i < n) ⟨by omega, this⟩
  have hψ_x : ∀ k, 1 ≤ k → k ≤ m → (ψ ^ k) x = (π ^ k) y := by
    intro k hk1 hkm
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [pow_add, pow_one, pow_add, pow_one, Perm.mul_apply, Perm.mul_apply]
    have hstep1 : ψ x = π y := by simp [ψ]
    change (ψ ^ k') (ψ x) = (π ^ k') (π y)
    rw [hstep1]
    apply mul_swap_pow_eq (π y) k'
    intro i hi
    have hpow : (π ^ i) (π y) = (π ^ (i + 1)) y := by rw [pow_succ, Perm.mul_apply]
    rw [hpow]
    exact ⟨hm_min (i + 1) (by omega) (by omega), hm_no_y (i + 1) (by omega) (by omega)⟩
  have hψ_y : ∀ k, 1 ≤ k → k ≤ n → (ψ ^ k) y = (π ^ k) x := by
    intro k hk1 hkn
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [pow_add, pow_one, pow_add, pow_one, Perm.mul_apply, Perm.mul_apply]
    have hstep1 : ψ y = π x := by simp [ψ]
    change (ψ ^ k') (ψ y) = (π ^ k') (π x)
    rw [hstep1]
    apply mul_swap_pow_eq (π x) k'
    intro i hi
    have hpow : (π ^ i) (π x) = (π ^ (i + 1)) x := by rw [pow_succ, Perm.mul_apply]
    rw [hpow]
    exact ⟨hn_no_x (i + 1) (by omega) (by omega), hn_min (i + 1) (by omega) (by omega)⟩
  have hψ_xm : (ψ ^ m) x = x := (hψ_x m (by omega) le_rfl).trans hm_spec.2
  have hψ_yn : (ψ ^ n) y = y := (hψ_y n (by omega) le_rfl).trans hn_spec.2
  have hψ_x_mod : ∀ k : ℕ, (ψ ^ k) x = (ψ ^ (k % m)) x := by
    intro k
    have hdiv := Nat.div_add_mod k m
    conv_lhs => rw [← hdiv, add_comm, pow_add]
    rw [Perm.mul_apply]
    have hmul : ∀ q : ℕ, (ψ ^ (m * q)) x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q' ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hψ_xm, ih]
    rw [hmul]
  have hψ_y_mod : ∀ k : ℕ, (ψ ^ k) y = (ψ ^ (k % n)) y := by
    intro k
    have hdiv := Nat.div_add_mod k n
    conv_lhs => rw [← hdiv, add_comm, pow_add]
    rw [Perm.mul_apply]
    have hmul : ∀ q : ℕ, (ψ ^ (n * q)) y = y := by
      intro q
      induction q with
      | zero => simp
      | succ q' ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hψ_yn, ih]
    rw [hmul]
  have hnot_same : ¬ ψ.SameCycle x y := by
    intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [hψ_x_mod k] at hk
    have hrem : k % m < m := Nat.mod_lt k hm_spec.1
    by_cases h0 : k % m = 0
    · rw [h0] at hk; exact hne (by simpa using hk)
    · rw [hψ_x (k % m) (by omega) (by omega)] at hk
      exact hm_no_y (k % m) (by omega) hrem hk
  have horb_split : orbitSet π x = orbitSet ψ x ∪ orbitSet ψ y := by
    ext z
    simp only [Finset.mem_union, mem_orbitSet]
    constructor
    · intro hxz
      have hπ_per : (π ^ (m + n)) x = x := by
        rw [pow_add, Perm.mul_apply, hn_spec.2, hm_spec.2]
      obtain ⟨k, hk⟩ := hxz.exists_nat_pow_eq
      have hk_mod : (π ^ k) x = (π ^ (k % (m + n))) x := by
        have hdiv := Nat.div_add_mod k (m + n)
        conv_lhs => rw [← hdiv, add_comm, pow_add]
        rw [Perm.mul_apply]
        have hmul : ∀ q : ℕ, (π ^ ((m + n) * q)) x = x := by
          intro q; induction q with
          | zero => simp
          | succ q' ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hπ_per, ih]
        rw [hmul]
      rw [hk_mod] at hk
      set r := k % (m + n)
      have hr : r < m + n := Nat.mod_lt k (by omega)
      by_cases h0 : r = 0
      · left; rw [h0] at hk; simpa using hk ▸ Perm.SameCycle.rfl
      · by_cases hrn : r ≤ n
        · right
          refine ⟨(r : ℤ), ?_⟩
          rw [zpow_natCast, hψ_y r (by omega) hrn, hk]
        · left
          refine ⟨((r - n : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, hψ_x (r - n) (by omega) (by omega)]
          rw [← hn_spec.2, ← Perm.mul_apply, ← pow_add, show r - n + n = r by omega, hk]
    · rintro (h | h)
      · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
        rw [hψ_x_mod k] at hk
        have hrem : k % m < m := Nat.mod_lt k hm_spec.1
        by_cases h0 : k % m = 0
        · rw [h0] at hk; simpa using hk ▸ Perm.SameCycle.rfl
        · rw [hψ_x (k % m) (by omega) (by omega)] at hk
          rw [← hk]
          exact hsame.trans ⟨((k % m : ℕ) : ℤ), zpow_natCast π (k % m) ▸ rfl⟩
      · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
        rw [hψ_y_mod k] at hk
        have hrem : k % n < n := Nat.mod_lt k hn_spec.1
        by_cases h0 : k % n = 0
        · rw [h0] at hk; simpa using hk ▸ hsame
        · rw [hψ_y (k % n) (by omega) (by omega)] at hk
          rw [← hk]
          exact ⟨((k % n : ℕ) : ℤ), zpow_natCast π (k % n) ▸ rfl⟩
  have hother : ∀ z, ¬ π.SameCycle x z → orbitSet ψ z = orbitSet π z := by
    intro z hnot
    have hpow_eq : ∀ k : ℕ, (ψ ^ k) z = (π ^ k) z := fun k => by
      apply mul_swap_pow_eq z k
      intro i _
      constructor
      · intro hix; exact hnot (Perm.SameCycle.symm ⟨(i : ℤ), by simpa using hix⟩)
      · intro hiy; exact hnot (hsame.trans (Perm.SameCycle.symm ⟨(i : ℤ), by simpa using hiy⟩))
    ext w
    simp only [mem_orbitSet]
    constructor
    · intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨(k : ℤ), by rw [zpow_natCast, ← hpow_eq k]; exact hk⟩
    · intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨(k : ℤ), by rw [zpow_natCast, hpow_eq k]; exact hk⟩
  have hcount : numOrbits ψ = numOrbits π + 1 := by
    simp only [numOrbits]
    let Oπ := Finset.univ.image (orbitSet π)
    let Oψ := Finset.univ.image (orbitSet ψ)
    have hmem_x : orbitSet π x ∈ Oπ := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hnot_Ox : orbitSet ψ x ∉ Oπ.erase (orbitSet π x) := by
      intro hmem
      rcases Finset.mem_erase.mp hmem with ⟨hneO, hmem'⟩
      rcases Finset.mem_image.mp hmem' with ⟨z, _, hz⟩
      have hx_in : x ∈ orbitSet π z := by rw [hz]; exact mem_orbitSet_self ψ x
      have hsame_xz : π.SameCycle x z := (mem_orbitSet.mp hx_in).symm
      exact hneO (hz.symm.trans (orbitSet_eq_iff.mpr hsame_xz).symm)
    have hnot_Oy : orbitSet ψ y ∉ Oπ.erase (orbitSet π x) := by
      intro hmem
      rcases Finset.mem_erase.mp hmem with ⟨hneO, hmem'⟩
      rcases Finset.mem_image.mp hmem' with ⟨z, _, hz⟩
      have hy_in : y ∈ orbitSet π z := by rw [hz]; exact mem_orbitSet_self ψ y
      have hsame_xz : π.SameCycle x z := hsame.trans (mem_orbitSet.mp hy_in).symm
      exact hneO (hz.symm.trans (orbitSet_eq_iff.mpr hsame_xz).symm)
    have hne_xyO : orbitSet ψ x ≠ orbitSet ψ y := fun h => hnot_same (orbitSet_eq_iff.mp h)
    have hset_eq : Oψ = insert (orbitSet ψ x) (insert (orbitSet ψ y) (Oπ.erase (orbitSet π x))) := by
      ext S
      simp only [Finset.mem_insert, Finset.mem_erase, Oψ, Oπ, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, rfl⟩
        by_cases hxz : π.SameCycle x z
        · have hz_in : z ∈ orbitSet ψ x ∪ orbitSet ψ y := by rw [← horb_split]; exact mem_orbitSet.mpr hxz
          rcases Finset.mem_union.mp hz_in with hzx | hzy
          · exact Or.inl (orbitSet_eq_iff.mpr (mem_orbitSet.mp hzx).symm)
          · exact Or.inr (Or.inl (orbitSet_eq_iff.mpr (mem_orbitSet.mp hzy).symm))
        · refine Or.inr (Or.inr ⟨?_, z, (hother z hxz).symm⟩)
          rw [hother z hxz]
          intro heq
          exact hxz (orbitSet_eq_iff.mp heq.symm)
      · rintro (rfl | rfl | ⟨hneO, z, rfl⟩)
        · exact ⟨x, rfl⟩
        · exact ⟨y, rfl⟩
        · have hnot : ¬ π.SameCycle x z := fun h => hneO (orbitSet_eq_iff.mpr h).symm
          exact ⟨z, hother z hnot⟩
    change Oψ.card = Oπ.card + 1
    rw [hset_eq, Finset.card_insert_of_notMem (by simp [hne_xyO, hnot_Ox]),
        Finset.card_insert_of_notMem hnot_Oy, Finset.card_erase_of_mem hmem_x]
    have hpos : 0 < Oπ.card := Finset.card_pos.mpr ⟨orbitSet π x, hmem_x⟩
    omega
  exact ⟨hnot_same, horb_split, hother, hcount⟩

/-- Single Transposition Lemma (Merging direction):
If `¬ π.SameCycle x y`, then in `ψ := π * swap x y`, `x` and `y` lie in the SAME cycle
and `numOrbits (π * swap x y) + 1 = numOrbits π`. -/
theorem perm_mul_swap_merge {π : Perm D} {x y : D} (hnot : ¬ π.SameCycle x y) :
    let ψ := π * swap x y
    ψ.SameCycle x y ∧ numOrbits ψ + 1 = numOrbits π := by
  classical
  intro ψ
  have hne : x ≠ y := fun h => hnot (h ▸ Perm.SameCycle.rfl)
  have hpos_xx : ∃ n : ℕ, 0 < n ∧ (π ^ n) x = x := by
    have : π.SameCycle x (π x) := ⟨1, rfl⟩
    obtain ⟨k, hk⟩ := this.symm.exists_nat_pow_eq
    refine ⟨k + 1, Nat.succ_pos _, ?_⟩
    rw [pow_succ, Perm.mul_apply, hk]
  let n := Nat.find hpos_xx
  have hn_spec : 0 < n ∧ (π ^ n) x = x := Nat.find_spec hpos_xx
  have hn_min : ∀ i, 0 < i → i < n → (π ^ i) x ≠ x := fun i hi1 hi2 h =>
    Nat.find_min hpos_xx hi2 ⟨hi1, h⟩
  have hsame_ψ : ψ.SameCycle x y := by
    apply Perm.SameCycle.symm
    refine ⟨(n : ℤ), ?_⟩
    obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' hn_spec.1
    rw [zpow_natCast, hn', pow_add, pow_one, Perm.mul_apply]
    have hstep1 : ψ y = π x := by simp [ψ]
    rw [hstep1]
    have hpow := mul_swap_pow_eq (π := π) (x := x) (y := y) (π x) n' (by
      intro i hi
      have hp : (π ^ i) (π x) = (π ^ (i + 1)) x := by rw [pow_succ, Perm.mul_apply]
      rw [hp]
      refine ⟨hn_min (i + 1) (by omega) (by omega), ?_⟩
      intro hiy
      exact hnot ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hiy⟩)
    rw [hpow, ← Perm.mul_apply, ← pow_succ, ← hn', hn_spec.2]
  have hsplit := perm_mul_swap_split (π := ψ) hne hsame_ψ
  have hback : ψ * swap x y = π := by simp [ψ, mul_assoc]
  rw [hback] at hsplit
  exact ⟨hsame_ψ, hsplit.2.2.2.symm⟩

/-- Left-multiplication variant of the splitting lemma. -/
lemma numOrbits_swap_mul_sameCycle {π : Perm D} {x y : D} (hne : x ≠ y) (hsame : π.SameCycle x y) :
    numOrbits (swap x y * π) = numOrbits π + 1 := by
  have hconj : swap x y * π = π⁻¹ * (π * swap x y) * (π⁻¹)⁻¹ := by group
  rw [hconj, numOrbits_conj]
  exact (perm_mul_swap_split hne hsame).2.2.2

/-- Restricting a permutation `π` that fixes `x` to `{z // z ≠ x}` reduces `numOrbits` by `1`. -/
lemma numOrbits_subtype_of_fix {π : Perm D} {x : D} (hfix : π x = x) :
    let p : D → Prop := fun z => z ≠ x
    have hp : ∀ z, p (π z) ↔ p z := fun z => by
      simp only [p, ne_eq, not_iff_not]
      exact ⟨fun h => π.injective (h.trans hfix.symm), fun h => h ▸ hfix⟩
    numOrbits (π.subtypePerm hp) + 1 = numOrbits π := by
  classical
  intro p hp
  let π' : Perm { z // z ≠ x } := π.subtypePerm hp
  have horb_x : orbitSet π x = {x} := by
    ext z
    simp only [mem_orbitSet, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      have hpow : ∀ j : ℕ, (π ^ j) x = x := by
        intro j
        induction j with
        | zero => simp
        | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
      exact ((hpow k).symm.trans hk).symm
    · rintro rfl; exact Perm.SameCycle.rfl
  let lift : Finset { z // z ≠ x } → Finset D := fun s => s.image Subtype.val
  have hlift_inj : Function.Injective lift := finset_image_injective Subtype.val_injective
  have horb_lift : ∀ z : { z // z ≠ x }, orbitSet π z.1 = lift (orbitSet π' z) := fun z => by
    ext w
    simp only [lift, Finset.mem_image, mem_orbitSet]
    constructor
    · intro hzw
      have hwx : w ≠ x := fun h => by
        rw [h] at hzw
        have : z.1 ∈ orbitSet π x := mem_orbitSet.mpr hzw.symm
        rw [horb_x, Finset.mem_singleton] at this
        exact z.2 this
      exact ⟨⟨w, hwx⟩, Perm.sameCycle_subtypePerm.mpr hzw, rfl⟩
    · rintro ⟨a, hza, rfl⟩
      exact Perm.sameCycle_subtypePerm.mp hza
  have hmap : Finset.univ.image (orbitSet π) =
      insert {x} ((Finset.univ.image (orbitSet π')).image lift) := by
    ext S
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hzx : z = x
      · left; rw [hzx, horb_x]
      · right; exact ⟨orbitSet π' ⟨z, hzx⟩, ⟨⟨z, hzx⟩, rfl⟩, (horb_lift ⟨z, hzx⟩).symm⟩
    · rintro (rfl | ⟨_, ⟨z, rfl⟩, rfl⟩)
      · exact ⟨x, horb_x⟩
      · exact ⟨z.1, horb_lift z⟩
  have hnot_in : ({x} : Finset D) ∉ (Finset.univ.image (orbitSet π')).image lift := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨T, hT, hlift⟩
    rcases Finset.mem_image.mp hT with ⟨⟨z, hzx⟩, _, rfl⟩
    have hz_in : z ∈ ({x} : Finset D) := by
      rw [← hlift]; exact Finset.mem_image_of_mem Subtype.val (mem_orbitSet_self π' ⟨z, hzx⟩)
    exact hzx (Finset.mem_singleton.mp hz_in)
  simp only [numOrbits]
  rw [hmap, Finset.card_insert_of_notMem hnot_in, Finset.card_image_of_injective _ hlift_inj]

/-- Restricting a permutation `π` that fixes BOTH `x` and `y` (`x ≠ y`) to `{z // z ≠ x ∧ z ≠ y}`
reduces `numOrbits` by `2`. -/
lemma numOrbits_subtype_of_fix_two {π : Perm D} {x y : D} (hne : x ≠ y)
    (hx : π x = x) (hy : π y = y) :
    let p : D → Prop := fun z => z ≠ x ∧ z ≠ y
    have hp : ∀ z, p (π z) ↔ p z := fun z => by
      simp only [p, ne_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (by rw [h, hx]), fun h => h2 (by rw [h, hy])⟩,
             fun ⟨h1, h2⟩ => ⟨fun h => h1 (π.injective (h.trans hx.symm)),
                              fun h => h2 (π.injective (h.trans hy.symm))⟩⟩
    numOrbits (π.subtypePerm hp) + 2 = numOrbits π := by
  intro p hp
  have hpx : ∀ z, (π z ≠ x) ↔ (z ≠ x) := fun z => by
    simp only [ne_eq, not_iff_not]
    exact ⟨fun h => π.injective (h.trans hx.symm), fun h => by rw [h, hx]⟩
  let π1 : Perm { z // z ≠ x } := π.subtypePerm hpx
  have h1 : numOrbits π1 + 1 = numOrbits π := numOrbits_subtype_of_fix hx
  have hfix_y : π1 ⟨y, hne.symm⟩ = ⟨y, hne.symm⟩ := Subtype.ext hy
  have hpy : ∀ w : { z // z ≠ x }, (π1 w ≠ ⟨y, hne.symm⟩) ↔ (w ≠ ⟨y, hne.symm⟩) := fun w => by
    simp only [ne_eq, not_iff_not]
    exact ⟨fun h => π1.injective (h.trans hfix_y.symm), fun h => by rw [h, hfix_y]⟩
  let π2 : Perm { w : { z // z ≠ x } // w ≠ ⟨y, hne.symm⟩ } := π1.subtypePerm hpy
  have h2 : numOrbits π2 + 1 = numOrbits π1 := numOrbits_subtype_of_fix hfix_y
  let e : { z // p z } ≃ { w : { z // z ≠ x } // w ≠ ⟨y, hne.symm⟩ } :=
    { toFun := fun ⟨z, hz1, hz2⟩ => ⟨⟨z, hz1⟩, fun h => hz2 (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨z, hz1⟩, hz2⟩ => ⟨z, hz1, fun h => hz2 (Subtype.ext h)⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hconj : e.permCongr (π.subtypePerm hp) = π2 := by
    ext ⟨⟨z, hz1⟩, hz2⟩; rfl
  have h3 : numOrbits (π.subtypePerm hp) = numOrbits π2 := by
    rw [← hconj, numOrbits_permCongr]
  omega

/-- Excising a single element `x` from `π` via `ψ = swap x (π x) * π` preserves `SameCycle`
for any two elements `a, b ≠ x`. -/
lemma sameCycle_swap_excise {π : Perm D} {x a b : D}
    (ha : a ≠ x) (hb : b ≠ x) (hsame : π.SameCycle a b) :
    (swap x (π x) * π).SameCycle a b := by
  let ψ := swap x (π x) * π
  by_cases hfix : π x = x
  · have hψ : ψ = π := by ext z; simp [ψ, hfix]
    change ψ.SameCycle a b
    rwa [hψ]
  · obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
    suffices ∀ n : ℕ, ∀ c : D, c ≠ x → (π ^ n) c = b → ψ.SameCycle c b from
      this k a ha hk
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hc hcb
      cases n with
      | zero =>
        have : c = b := by simpa using hcb
        exact this ▸ Perm.SameCycle.rfl
      | succ m =>
        by_cases hπc : π c = x
        · have hψc : ψ c = π x := by simp [ψ, hπc]
          cases m with
          | zero =>
            exfalso; exact hb (hπc.symm.trans (by simpa using hcb)).symm
          | succ m' =>
            have hrest : (π ^ m') (π x) = b := by
              rw [← hπc, ← Perm.mul_apply, ← pow_succ, ← Perm.mul_apply, ← pow_succ]
              exact hcb
            have hstep : ψ.SameCycle c (π x) := ⟨1, by simpa using hψc⟩
            exact hstep.trans (ih m' (by omega) (π x) hfix hrest)
        · have hψc : ψ c = π c := by
            dsimp only [ψ]; rw [Perm.mul_apply]
            have hne2 : π c ≠ π x := fun h => hc (π.injective h)
            rw [swap_apply_of_ne_of_ne hπc hne2]
          have hstep : ψ.SameCycle c (π c) := ⟨1, by simpa using hψc⟩
          have hrest : (π ^ m) (π c) = b := by
            rw [← Perm.mul_apply, ← pow_succ]; exact hcb
          exact hstep.trans (ih m (by omega) (π c) hπc hrest)

end PermOrbits

section DartMapDef

/-- A finite combinatorial map on dart type `D`:
- `α` is a fixed-point-free involution pairing opposite darts of each edge,
- `σ` is the vertex rotation (CCW cyclic order of darts around each vertex),
- face permutation `φ := σ⁻¹ * α` traces faces with face interior on the LEFT. -/
structure DartMap (D : Type*) [Fintype D] [DecidableEq D] where
  α : Perm D
  σ : Perm D
  α_inv : ∀ d, α (α d) = d
  α_no_fix : ∀ d, α d ≠ d

namespace DartMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Face permutation `φ = σ⁻¹ ∘ α` (walking a dart keeps the face interior on the LEFT). -/
def φ (M : DartMap D) : Perm D := M.σ⁻¹ * M.α

/-- Dual combinatorial map: same darts and `α`, with `σ* = φ`. -/
def dual (M : DartMap D) : DartMap D where
  α := M.α
  σ := M.φ
  α_inv := M.α_inv
  α_no_fix := M.α_no_fix

/-- Mirror combinatorial map: reverses all vertex rotations (`σ ↦ σ⁻¹`). -/
def mirror (M : DartMap D) : DartMap D where
  α := M.α
  σ := M.σ⁻¹
  α_inv := M.α_inv
  α_no_fix := M.α_no_fix

lemma α_symm_eq (M : DartMap D) : M.α⁻¹ = M.α := by
  ext d
  apply M.α.injective
  simp [M.α_inv]

lemma dual_φ (M : DartMap D) : M.dual.φ = M.α * M.σ * M.α⁻¹ := by
  ext d
  simp [dual, φ, M.α_symm_eq, mul_assoc]

lemma mirror_φ (M : DartMap D) : M.mirror.φ = M.α * M.φ⁻¹ * M.α⁻¹ := by
  ext d
  simp [mirror, φ, M.α_symm_eq, mul_assoc, M.α_inv]

/-- Reachability between darts in the underlying map (generated by `α` and `σ`). -/
def MapReach (M : DartMap D) (x y : D) : Prop :=
  Relation.ReflTransGen (fun a b => b = M.α a ∨ b = M.σ a) x y

lemma mapReach_refl (M : DartMap D) (x : D) : M.MapReach x x :=
  Relation.ReflTransGen.refl

lemma mapReach_trans (M : DartMap D) {x y z : D} (h1 : M.MapReach x y) (h2 : M.MapReach y z) :
    M.MapReach x z :=
  Relation.ReflTransGen.trans h1 h2

lemma mapReach_α (M : DartMap D) (x : D) : M.MapReach x (M.α x) :=
  Relation.ReflTransGen.single (Or.inl rfl)

lemma mapReach_σ (M : DartMap D) (x : D) : M.MapReach x (M.σ x) :=
  Relation.ReflTransGen.single (Or.inr rfl)

lemma mapReach_σ_pow (M : DartMap D) (x : D) (k : ℕ) : M.MapReach x ((M.σ ^ k) x) := by
  induction k with
  | zero => exact M.mapReach_refl x
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply]
    exact M.mapReach_trans ih (M.mapReach_σ _)

lemma mapReach_of_sameCycle_σ (M : DartMap D) {x y : D} (h : M.σ.SameCycle x y) :
    M.MapReach x y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact M.mapReach_σ_pow x k

lemma mapReach_σ_inv (M : DartMap D) (x : D) : M.MapReach x (M.σ⁻¹ x) :=
  M.mapReach_of_sameCycle_σ ⟨-1, by simp⟩

lemma mapReach_φ (M : DartMap D) (x : D) : M.MapReach x (M.φ x) :=
  M.mapReach_trans (M.mapReach_α x) (M.mapReach_σ_inv (M.α x))

lemma mapReach_φ_pow (M : DartMap D) (x : D) (k : ℕ) : M.MapReach x ((M.φ ^ k) x) := by
  induction k with
  | zero => exact M.mapReach_refl x
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply]
    exact M.mapReach_trans ih (M.mapReach_φ _)

lemma mapReach_of_sameCycle_φ (M : DartMap D) {x y : D} (h : M.φ.SameCycle x y) :
    M.MapReach x y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact M.mapReach_φ_pow x k

lemma mapReach_symm (M : DartMap D) {x y : D} (h : M.MapReach x y) : M.MapReach y x := by
  induction h with
  | refl => exact M.mapReach_refl x
  | @tail b c _ hbc ih =>
    refine M.mapReach_trans ?_ ih
    rcases hbc with rfl | rfl
    · simpa [M.α_inv] using M.mapReach_α (M.α b)
    · simpa using M.mapReach_σ_inv (M.σ b)

lemma mapReach_dual (M : DartMap D) (x y : D) : M.dual.MapReach x y ↔ M.MapReach x y := by
  constructor
  · intro h
    induction h with
    | refl => exact M.mapReach_refl x
    | @tail b c _ hbc ih =>
      refine M.mapReach_trans ih ?_
      rcases hbc with rfl | rfl
      · exact M.mapReach_α b
      · exact M.mapReach_φ b
  · intro h
    induction h with
    | refl => exact M.dual.mapReach_refl x
    | @tail b c _ hbc ih =>
      refine M.dual.mapReach_trans ih ?_
      rcases hbc with rfl | rfl
      · exact M.dual.mapReach_α b
      · have hstep : M.σ b = M.α (M.dual.φ (M.α b)) := by
          rw [M.dual_φ]; simp [M.α_symm_eq, M.α_inv]
        rw [hstep]
        exact M.dual.mapReach_trans (M.dual.mapReach_α b)
          (M.dual.mapReach_trans (M.dual.mapReach_φ (M.α b)) (M.dual.mapReach_α _))

/-- Connected component of `x` in `M`. -/
noncomputable def compSet (M : DartMap D) (x : D) : Finset D :=
  by classical exact Finset.univ.filter (fun y => M.MapReach x y)

lemma mem_compSet {M : DartMap D} {x y : D} : y ∈ M.compSet x ↔ M.MapReach x y := by
  classical simp [compSet]

lemma compSet_eq_iff {M : DartMap D} {x y : D} :
    M.compSet x = M.compSet y ↔ M.MapReach x y := by
  constructor
  · intro h
    have : y ∈ M.compSet x := h ▸ mem_compSet.mpr (M.mapReach_refl y)
    exact mem_compSet.mp this
  · intro h
    ext z; simp only [mem_compSet]
    exact ⟨fun hxz => M.mapReach_trans (M.mapReach_symm h) hxz, fun hyz => M.mapReach_trans h hyz⟩

noncomputable def numVerts (M : DartMap D) : ℕ := numOrbits M.σ
noncomputable def numEdges (M : DartMap D) : ℕ := numOrbits M.α
noncomputable def numFaces (M : DartMap D) : ℕ := numOrbits M.φ
noncomputable def numComps (M : DartMap D) : ℕ :=
  by classical exact (Finset.univ.image M.compSet).card

/-- Euler characteristic `|V| - |E| + |F|`. -/
noncomputable def eulerChar (M : DartMap D) : ℤ :=
  (M.numVerts : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ)

/-- Genus-0 combinatorial map: `|V| - |E| + |F| = 2 C`. -/
def IsGenusZero (M : DartMap D) : Prop :=
  M.eulerChar = 2 * (M.numComps : ℤ)

lemma dual_numVerts (M : DartMap D) : M.dual.numVerts = M.numFaces := rfl
lemma dual_numEdges (M : DartMap D) : M.dual.numEdges = M.numEdges := rfl
lemma dual_numFaces (M : DartMap D) : M.dual.numFaces = M.numVerts := by
  simp only [numFaces, numVerts, M.dual_φ, numOrbits_conj]
lemma dual_numComps (M : DartMap D) : M.dual.numComps = M.numComps := by
  classical
  have hcomp : M.dual.compSet = M.compSet := funext fun x => by
    ext y; simp [mem_compSet, M.mapReach_dual]
  simp [numComps, hcomp]

lemma dual_isGenusZero_iff (M : DartMap D) : M.dual.IsGenusZero ↔ M.IsGenusZero := by
  simp only [IsGenusZero, eulerChar, dual_numVerts, dual_numEdges, dual_numFaces, dual_numComps]
  omega

lemma mirror_numVerts (M : DartMap D) : M.mirror.numVerts = M.numVerts := numOrbits_inv M.σ
lemma mirror_numEdges (M : DartMap D) : M.mirror.numEdges = M.numEdges := rfl
lemma mirror_numFaces (M : DartMap D) : M.mirror.numFaces = M.numFaces := by
  simp only [numFaces, M.mirror_φ, numOrbits_conj, numOrbits_inv]

lemma mirror_mapReach (M : DartMap D) (x y : D) : M.mirror.MapReach x y ↔ M.MapReach x y := by
  constructor
  · intro h
    induction h with
    | refl => exact M.mapReach_refl x
    | @tail b c _ hbc ih =>
      refine M.mapReach_trans ih ?_
      rcases hbc with rfl | rfl
      · exact M.mapReach_α b
      · exact M.mapReach_σ_inv b
  · intro h
    induction h with
    | refl => exact M.mirror.mapReach_refl x
    | @tail b c _ hbc ih =>
      refine M.mirror.mapReach_trans ih ?_
      rcases hbc with rfl | rfl
      · exact M.mirror.mapReach_α b
      · simpa [mirror] using M.mirror.mapReach_σ_inv b

lemma mirror_numComps (M : DartMap D) : M.mirror.numComps = M.numComps := by
  classical
  have hcomp : M.mirror.compSet = M.compSet := funext fun x => by
    ext y; simp [mem_compSet, M.mirror_mapReach]
  simp [numComps, hcomp]

lemma mirror_isGenusZero_iff (M : DartMap D) : M.mirror.IsGenusZero ↔ M.IsGenusZero := by
  simp only [IsGenusZero, eulerChar, mirror_numVerts, mirror_numEdges, mirror_numFaces, mirror_numComps]

/-- Transport a `DartMap` along an equivalence `D₁ ≃ D₂`. -/
def equivCongr {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂]
    (e : D₁ ≃ D₂) (M : DartMap D₁) : DartMap D₂ where
  α := e.permCongr M.α
  σ := e.permCongr M.σ
  α_inv d := by simp [M.α_inv]
  α_no_fix d h := M.α_no_fix (e.symm d) (by simpa using congrArg e.symm h)

/-- Helper: extended `σ` after excising `d` and `M.α d`. -/
def deleteEdgeSigmaExt (M : DartMap D) (d : D) : Perm D :=
  let σ₁ : Perm D := swap d (M.σ d) * M.σ
  swap (M.α d) (σ₁ (M.α d)) * σ₁

lemma deleteEdgeSigmaExt_fix_d (M : DartMap D) (d : D) :
    M.deleteEdgeSigmaExt d d = d := by
  dsimp only [deleteEdgeSigmaExt]
  set σ₁ : Perm D := swap d (M.σ d) * M.σ
  have hne : d ≠ M.α d := (M.α_no_fix d).symm
  have hσ₁_d : σ₁ d = d := by simp [σ₁]
  by_cases h1 : σ₁ (M.α d) = d
  · exfalso; exact hne (σ₁.injective (hσ₁_d.trans h1.symm))
  · rw [Perm.mul_apply, hσ₁_d, swap_apply_of_ne_of_ne hne (Ne.symm h1)]

lemma deleteEdgeSigmaExt_fix_αd (M : DartMap D) (d : D) :
    M.deleteEdgeSigmaExt d (M.α d) = M.α d := by
  simp [deleteEdgeSigmaExt]

/-- Delete the edge `{d, M.α d}` from `M`, yielding a `DartMap` on `{x : D // x ≠ d ∧ x ≠ M.α d}`. -/
def deleteEdge (M : DartMap D) (d : D) : DartMap { x : D // x ≠ d ∧ x ≠ M.α d } :=
  let d' := M.α d
  let σ₂ := M.deleteEdgeSigmaExt d
  have hσ₂_d : σ₂ d = d := M.deleteEdgeSigmaExt_fix_d d
  have hσ₂_d' : σ₂ d' = d' := M.deleteEdgeSigmaExt_fix_αd d
  have hα_ext_d : (M.α * swap d d') d = d := by simp [d', M.α_inv]
  have hα_ext_d' : (M.α * swap d d') d' = d' := by simp [d']
  have hα_p : ∀ z : D, ((M.α * swap d d') z ≠ d ∧ (M.α * swap d d') z ≠ d') ↔ (z ≠ d ∧ z ≠ d') := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (by rw [h, hα_ext_d]), fun h => h2 (by rw [h, hα_ext_d'])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 ((M.α * swap d d').injective (h.trans hα_ext_d.symm)),
             fun h => h2 ((M.α * swap d d').injective (h.trans hα_ext_d'.symm))⟩
  have hσ_p : ∀ z : D, (σ₂ z ≠ d ∧ σ₂ z ≠ d') ↔ (z ≠ d ∧ z ≠ d') := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (by rw [h, hσ₂_d]), fun h => h2 (by rw [h, hσ₂_d'])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (σ₂.injective (h.trans hσ₂_d.symm)),
             fun h => h2 (σ₂.injective (h.trans hσ₂_d'.symm))⟩
  { α := (M.α * swap d d').subtypePerm hα_p
    σ := σ₂.subtypePerm hσ_p
    α_inv := fun ⟨z, hz1, hz2⟩ => by
      apply Subtype.ext
      change (M.α * swap d d') ((M.α * swap d d') z) = z
      have hstep : (M.α * swap d d') z = M.α z := by
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne hz1 hz2]
      have hαz1 : M.α z ≠ d := fun h => hz2 (M.α.injective (by simpa [d', M.α_inv] using h))
      have hαz2 : M.α z ≠ d' := fun h => hz1 (M.α.injective (by simpa [d'] using h))
      rw [hstep, Perm.mul_apply, swap_apply_of_ne_of_ne hαz1 hαz2, M.α_inv]
    α_no_fix := fun ⟨z, hz1, hz2⟩ h => by
      have hval := congrArg Subtype.val h
      change (M.α * swap d d') z = z at hval
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hz1 hz2] at hval
      exact M.α_no_fix z hval }

lemma deleteEdge_σ_val (M : DartMap D) (d : D) (x : { z : D // z ≠ d ∧ z ≠ M.α d }) :
    ((M.deleteEdge d).σ x).1 = M.deleteEdgeSigmaExt d x.1 := rfl

lemma deleteEdge_α_val (M : DartMap D) (d : D) (x : { z : D // z ≠ d ∧ z ≠ M.α d }) :
    ((M.deleteEdge d).α x).1 = M.α x.1 := by
  change (M.α * swap d (M.α d)) x.1 = M.α x.1
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne x.2.1 x.2.2]

/-- Key algebraic identity: exact vertex, edge, and face counts of `M.deleteEdge d`. -/
lemma deleteEdge_counts (M : DartMap D) (d : D) :
    let d' := M.α d
    let σ₁ : Perm D := swap d (M.σ d) * M.σ
    let M' := M.deleteEdge d
    let a₁ : ℤ := if M.σ d = d then 0 else 1
    let a₂ : ℤ := if σ₁ d' = d' then 0 else 1
    let δ : ℤ := if M.φ.SameCycle d d' then 1 else -1
    (M'.numVerts : ℤ) = (M.numVerts : ℤ) + a₁ + a₂ - 2 ∧
    (M'.numEdges : ℤ) = (M.numEdges : ℤ) - 1 ∧
    (M'.numFaces : ℤ) = (M.numFaces : ℤ) + δ + a₁ + a₂ - 2 := by
  intro d' σ₁ M' a₁ a₂ δ
  have hne : d ≠ d' := (M.α_no_fix d).symm
  let σ₂ : Perm D := M.deleteEdgeSigmaExt d
  have hσ₂_def : σ₂ = swap d' (σ₁ d') * σ₁ := rfl
  have hσ₂_d : σ₂ d = d := M.deleteEdgeSigmaExt_fix_d d
  have hσ₂_d' : σ₂ d' = d' := M.deleteEdgeSigmaExt_fix_αd d
  have hV1 : (numOrbits σ₁ : ℤ) = (M.numVerts : ℤ) + a₁ := by
    dsimp only [numVerts, a₁]
    by_cases h : M.σ d = d
    · have h1 : σ₁ = M.σ := by ext z; simp [σ₁, h]
      simp [h, h1]
    · simp only [h, ↓reduceIte]
      have := numOrbits_swap_mul_sameCycle (π := M.σ) (Ne.symm h) ⟨1, rfl⟩
      dsimp only [σ₁]; omega
  have hV2 : (numOrbits σ₂ : ℤ) = (numOrbits σ₁ : ℤ) + a₂ := by
    rw [hσ₂_def]; dsimp only [a₂]
    by_cases h : σ₁ d' = d'
    · have h1 : swap d' (σ₁ d') * σ₁ = σ₁ := by ext z; simp [h]
      rw [h1]; simp [h]
    · simp only [h, ↓reduceIte]
      have := numOrbits_swap_mul_sameCycle (π := σ₁) (Ne.symm h) ⟨1, rfl⟩
      omega
  have hV : (M'.numVerts : ℤ) = (M.numVerts : ℤ) + a₁ + a₂ - 2 := by
    have hsub := numOrbits_subtype_of_fix_two hne hσ₂_d hσ₂_d'
    change numOrbits M'.σ + 2 = numOrbits σ₂ at hsub
    dsimp only [numVerts] at hV1 ⊢
    omega
  have hE : (M'.numEdges : ℤ) = (M.numEdges : ℤ) - 1 := by
    have h1 : 2 * M.numEdges = Fintype.card D := two_mul_numOrbits_involution M.α_inv M.α_no_fix
    have h2 : 2 * M'.numEdges = Fintype.card { x : D // x ≠ d ∧ x ≠ M.α d } :=
      two_mul_numOrbits_involution M'.α_inv M'.α_no_fix
    have hcard : Fintype.card { x : D // x ≠ d ∧ x ≠ M.α d } + 2 = Fintype.card D := by
      classical
      rw [Fintype.card_subtype]
      have hcompl : (Finset.univ.filter fun x : D => x ≠ d ∧ x ≠ M.α d) =
          Finset.univ \ {d, M.α d} := by ext x; simp
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair hne]
      have hge : 2 ≤ Fintype.card D := by
        have := Finset.card_le_univ ({d, M.α d} : Finset D)
        rwa [Finset.card_pair hne] at this
      omega
    omega
  let ψ₀ : Perm D := M.φ * swap d d'
  let ψ₁ : Perm D := swap d (ψ₀ d) * ψ₀
  let φ_ext : Perm D := σ₂⁻¹ * (M.α * swap d d')
  have hσ₁_inv : σ₁⁻¹ = swap d (M.σ⁻¹ d) * M.σ⁻¹ := inv_swap_mul_eq M.σ d
  have hσ₂_inv : σ₂⁻¹ = swap d' (σ₁⁻¹ d') * σ₁⁻¹ := inv_swap_mul_eq σ₁ d'
  have hψ₀_d : ψ₀ d = M.σ⁻¹ d := by simp [ψ₀, φ, d', M.α_inv]
  have hψ₁_eq : ψ₁ = σ₁⁻¹ * (M.α * swap d d') := by
    dsimp only [ψ₁]
    rw [hψ₀_d]
    dsimp only [ψ₀, φ]
    rw [hσ₁_inv, mul_assoc, mul_assoc]
  have hψ₁_d' : ψ₁ d' = σ₁⁻¹ d' := by
    rw [hψ₁_eq]; simp [d']
  have hφ_ext_eq : φ_ext = swap d' (ψ₁ d') * ψ₁ := by
    dsimp only [φ_ext]
    rw [hψ₁_d', hψ₁_eq, hσ₂_inv, mul_assoc]
  have hφ_ext_d : φ_ext d = d := by
    have h1 : σ₂⁻¹ d = d := by apply σ₂.injective; simpa using hσ₂_d.symm
    dsimp only [φ_ext]; rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left]; simpa [d', M.α_inv] using h1
  have hφ_ext_d' : φ_ext d' = d' := by
    have h1 : σ₂⁻¹ d' = d' := by apply σ₂.injective; simpa using hσ₂_d'.symm
    dsimp only [φ_ext]; rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right]; exact h1
  have hF0 : (numOrbits ψ₀ : ℤ) = (M.numFaces : ℤ) + δ := by
    dsimp only [numFaces, δ, ψ₀]
    by_cases h : M.φ.SameCycle d d'
    · simp only [h, ↓reduceIte]
      have := (perm_mul_swap_split hne h).2.2.2
      omega
    · simp only [h, ↓reduceIte]
      have := (perm_mul_swap_merge h).2
      omega
  have hF1 : (numOrbits ψ₁ : ℤ) = (numOrbits ψ₀ : ℤ) + a₁ := by
    dsimp only [a₁]
    have hiff : ψ₀ d = d ↔ M.σ d = d := by
      rw [hψ₀_d]
      exact ⟨fun h => by simpa using (congrArg (⇑M.σ) h).symm,
             fun h => by simpa using (congrArg (⇑M.σ⁻¹) h).symm⟩
    by_cases h : M.σ d = d
    · have h' : ψ₀ d = d := hiff.mpr h
      have h1 : ψ₁ = ψ₀ := by ext z; simp [ψ₁, h']
      simp [h, h1]
    · have h' : ψ₀ d ≠ d := fun h0 => h (hiff.mp h0)
      simp only [h, ↓reduceIte]
      have := numOrbits_swap_mul_sameCycle (π := ψ₀) (Ne.symm h') ⟨1, rfl⟩
      dsimp only [ψ₁]; omega
  have hF2 : (numOrbits φ_ext : ℤ) = (numOrbits ψ₁ : ℤ) + a₂ := by
    rw [hφ_ext_eq]; dsimp only [a₂]
    have hiff : ψ₁ d' = d' ↔ σ₁ d' = d' := by
      rw [hψ₁_d']
      exact ⟨fun h => by simpa using (congrArg (⇑σ₁) h).symm,
             fun h => by simpa using (congrArg (⇑σ₁⁻¹) h).symm⟩
    by_cases h : σ₁ d' = d'
    · have h' : ψ₁ d' = d' := hiff.mpr h
      have h1 : swap d' (ψ₁ d') * ψ₁ = ψ₁ := by ext z; simp [h']
      simp [h, h1]
    · have h' : ψ₁ d' ≠ d' := fun h0 => h (hiff.mp h0)
      simp only [h, ↓reduceIte]
      have := numOrbits_swap_mul_sameCycle (π := ψ₁) (Ne.symm h') ⟨1, rfl⟩
      omega
  have hF_sub : numOrbits M'.φ + 2 = numOrbits φ_ext := by
    have hsub := numOrbits_subtype_of_fix_two hne hφ_ext_d hφ_ext_d'
    have heq : M'.φ = φ_ext.subtypePerm (by
        intro z; simp only [ne_eq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (by rw [h, hφ_ext_d]), fun h => h2 (by rw [h, hφ_ext_d'])⟩,
               fun ⟨h1, h2⟩ => ⟨fun h => h1 (φ_ext.injective (h.trans hφ_ext_d.symm)),
                                fun h => h2 (φ_ext.injective (h.trans hφ_ext_d'.symm))⟩⟩) := by
      ext ⟨z, hz1, hz2⟩
      change (M'.σ⁻¹ * M'.α) ⟨z, hz1, hz2⟩ = φ_ext z
      rfl
    rw [heq]; exact hsub
  have hF : (M'.numFaces : ℤ) = (M.numFaces : ℤ) + δ + a₁ + a₂ - 2 := by
    dsimp only [numFaces] at hF0 ⊢
    omega
  exact ⟨hV, hE, hF⟩

/-- Reachability in `M.deleteEdge d` implies reachability in `M`. -/
lemma deleteEdge_mapReach_imp (M : DartMap D) (d : D)
    {x y : { z : D // z ≠ d ∧ z ≠ M.α d }}
    (h : (M.deleteEdge d).MapReach x y) : M.MapReach x.1 y.1 := by
  induction h with
  | refl => exact M.mapReach_refl x.1
  | @tail b c _ hbc ih =>
    refine M.mapReach_trans ih ?_
    rcases hbc with hα | hσ
    · have hval : c.1 = M.α b.1 := (congrArg Subtype.val hα).trans (M.deleteEdge_α_val d b)
      rw [hval]; exact M.mapReach_α b.1
    · have hval : c.1 = M.deleteEdgeSigmaExt d b.1 :=
        (congrArg Subtype.val hσ).trans (M.deleteEdge_σ_val d b)
      rw [hval]
      let d' := M.α d
      let σ₁ := swap d (M.σ d) * M.σ
      let σ₂ := swap d' (σ₁ d') * σ₁
      have hsame1 : M.σ.SameCycle b.1 (σ₁ b.1) := by
        dsimp only [σ₁]; rw [Perm.mul_apply]
        by_cases h1 : M.σ b.1 = d
        · rw [h1, swap_apply_left]
          exact ⟨(2 : ℤ), by change (M.σ * M.σ) b.1 = M.σ d; simp [h1]⟩
        · by_cases h2 : M.σ b.1 = M.σ d
          · exact (b.2.1 (M.σ.injective h2)).elim
          · rw [swap_apply_of_ne_of_ne h1 h2]; exact ⟨1, rfl⟩
      have hsame2 : M.σ.SameCycle (σ₁ b.1) (σ₂ b.1) := by
        change M.σ.SameCycle (σ₁ b.1) ((swap d' (σ₁ d')) (σ₁ b.1))
        by_cases h1 : σ₁ b.1 = d'
        · rw [h1, swap_apply_left]
          dsimp only [σ₁]; rw [Perm.mul_apply]
          by_cases h1' : M.σ d' = d
          · rw [h1', swap_apply_left]
            exact ⟨(2 : ℤ), by change (M.σ * M.σ) d' = M.σ d; simp [h1']⟩
          · by_cases h2' : M.σ d' = M.σ d
            · exact ((M.α_no_fix d) (M.σ.injective h2')).elim
            · rw [swap_apply_of_ne_of_ne h1' h2']; exact ⟨1, rfl⟩
        · by_cases h2 : σ₁ b.1 = σ₁ d'
          · exact (b.2.2 (σ₁.injective h2)).elim
          · rw [swap_apply_of_ne_of_ne h1 h2]
      exact M.mapReach_of_sameCycle_σ (hsame1.trans hsame2)

/-- Every step `a → b` in `M` with BOTH `a, b ∉ {d, α d}` is a valid step in `M.deleteEdge d`. -/
lemma deleteEdge_mapReach_step (M : DartMap D) (d : D)
    {a b : { z : D // z ≠ d ∧ z ≠ M.α d }}
    (hstep : b.1 = M.α a.1 ∨ b.1 = M.σ a.1) :
    (M.deleteEdge d).MapReach a b := by
  let M' := M.deleteEdge d
  rcases hstep with hα | hσ
  · have hEq : b = M'.α a := Subtype.ext (hα.trans (M.deleteEdge_α_val d a).symm)
    rw [hEq]; exact M'.mapReach_α a
  · have hEq : b = M'.σ a := by
      apply Subtype.ext
      rw [M.deleteEdge_σ_val d a]
      let d' := M.α d
      let σ₁ := swap d (M.σ d) * M.σ
      have h1 : σ₁ a.1 = b.1 := by
        dsimp only [σ₁]; rw [Perm.mul_apply, ← hσ]
        have hne1 : b.1 ≠ d := b.2.1
        have hne2 : b.1 ≠ M.σ d := fun h => a.2.1 (M.σ.injective (hσ.symm.trans h))
        rw [swap_apply_of_ne_of_ne hne1 hne2]
      change b.1 = (swap d' (σ₁ d')) (σ₁ a.1)
      rw [h1]
      have hne1 : b.1 ≠ d' := b.2.2
      have hne2 : b.1 ≠ σ₁ d' := fun h => a.2.2 (σ₁.injective (h1.trans h))
      rw [swap_apply_of_ne_of_ne hne1 hne2]
    rw [hEq]; exact M'.mapReach_σ a

/-- Every walk in `M` from `x ∈ D'` to `y` either stays in `D'` or hits `{d, α d}` via `M.σ`
from either `M.σ⁻¹ d` or `M.σ⁻¹ (M.α d)`. -/
lemma deleteEdge_reach_or_hit_pred (M : DartMap D) (d : D)
    {x y : D} (hx : x ≠ d ∧ x ≠ M.α d) (h : M.MapReach x y) :
    (∃ hy : y ≠ d ∧ y ≠ M.α d, (M.deleteEdge d).MapReach ⟨x, hx⟩ ⟨y, hy⟩) ∨
    (∃ w : { z : D // z ≠ d ∧ z ≠ M.α d },
      (w.1 = M.σ⁻¹ d ∨ w.1 = M.σ⁻¹ (M.α d)) ∧ (M.deleteEdge d).MapReach ⟨x, hx⟩ w) := by
  induction h with
  | refl =>
    exact Or.inl ⟨hx, (M.deleteEdge d).mapReach_refl ⟨x, hx⟩⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hb, ih_r⟩ | ih_hit
    · by_cases hc : c ≠ d ∧ c ≠ M.α d
      · exact Or.inl ⟨hc, (M.deleteEdge d).mapReach_trans ih_r
          (deleteEdge_mapReach_step M d (a := ⟨b, hb⟩) (b := ⟨c, hc⟩) hbc)⟩
      · right
        refine ⟨⟨b, hb⟩, ?_, ih_r⟩
        have hmem : c = d ∨ c = M.α d := by tauto
        rcases hbc with hα | hσ
        · exfalso
          rcases hmem with rfl | rfl
          · exact hb.2 (M.α.injective (by simpa [M.α_inv] using hα.symm))
          · exact hb.1 (M.α.injective hα.symm)
        · rcases hmem with rfl | rfl
          · left; exact (Perm.eq_inv_iff_eq.mpr hσ.symm)
          · right; exact (Perm.eq_inv_iff_eq.mpr hσ.symm)
    · exact Or.inr ih_hit

lemma deleteEdge_mapReach_off_comp (M : DartMap D) (d : D)
    {x y : { z : D // z ≠ d ∧ z ≠ M.α d }} (hnot : ¬ M.MapReach x.1 d) :
    (M.deleteEdge d).MapReach x y ↔ M.MapReach x.1 y.1 := by
  refine ⟨deleteEdge_mapReach_imp M d, fun h => ?_⟩
  rcases deleteEdge_reach_or_hit_pred M d x.2 h with ⟨_, hr⟩ | ⟨w, hw, hxw⟩
  · exact hr
  · exfalso
    apply hnot
    refine M.mapReach_trans (deleteEdge_mapReach_imp M d hxw) ?_
    rcases hw with hw1 | hw2
    · rw [hw1]; exact M.mapReach_of_sameCycle_σ ⟨1, by simp⟩
    · rw [hw2]
      exact M.mapReach_trans (M.mapReach_of_sameCycle_σ (y := M.α d) ⟨1, by simp⟩)
        (by simpa [M.α_inv] using M.mapReach_α (M.α d))

lemma deleteEdge_in_comp_hits_pred (M : DartMap D) (d : D)
    {x : { z : D // z ≠ d ∧ z ≠ M.α d }} (h : M.MapReach x.1 d) :
    ∃ w : { z : D // z ≠ d ∧ z ≠ M.α d },
      (w.1 = M.σ⁻¹ d ∨ w.1 = M.σ⁻¹ (M.α d)) ∧ (M.deleteEdge d).MapReach x w := by
  rcases deleteEdge_reach_or_hit_pred M d x.2 h with ⟨hd, _⟩ | hw
  · exact (hd.1 rfl).elim
  · exact hw

/-- Crucial Bridge–Face Implication (for ANY combinatorial map `M`):
If `p₁ = M.σ⁻¹ d` and `p₂ = M.σ⁻¹ (M.α d)` lie in `D'` and `¬ M.φ.SameCycle d (M.α d)`,
then `p₁` and `p₂` remain connected after deleting `{d, M.α d}`. -/
lemma deleteEdge_not_sameCycle_φ_imp_reach (M : DartMap D) (d : D)
    (hp1 : M.σ⁻¹ d ≠ d ∧ M.σ⁻¹ d ≠ M.α d)
    (hp2 : M.σ⁻¹ (M.α d) ≠ d ∧ M.σ⁻¹ (M.α d) ≠ M.α d)
    (hnot : ¬ M.φ.SameCycle d (M.α d)) :
    (M.deleteEdge d).MapReach ⟨M.σ⁻¹ d, hp1⟩ ⟨M.σ⁻¹ (M.α d), hp2⟩ := by
  let d' := M.α d
  let p₁ := M.σ⁻¹ d
  let p₂ := M.σ⁻¹ d'
  let ψ₀ : Perm D := M.φ * swap d d'
  let ψ₁ : Perm D := swap d (ψ₀ d) * ψ₀
  let φ_ext : Perm D := swap d' (ψ₁ d') * ψ₁
  have hψ₀_d : ψ₀ d = p₁ := by simp [ψ₀, φ, d', p₁, M.α_inv]
  have hψ₀_d' : ψ₀ d' = p₂ := by simp [ψ₀, φ, d', p₂]
  have hsame0 : ψ₀.SameCycle p₁ p₂ := by
    have hdd' : ψ₀.SameCycle d d' := (perm_mul_swap_merge hnot).1
    have h1 : ψ₀.SameCycle d p₁ := ⟨1, by simpa using hψ₀_d⟩
    have h2 : ψ₀.SameCycle d' p₂ := ⟨1, by simpa using hψ₀_d'⟩
    exact h1.symm.trans (hdd'.trans h2)
  have hsame1 : ψ₁.SameCycle p₁ p₂ := sameCycle_swap_excise hp1.1 hp2.1 hsame0
  have hsame2 : φ_ext.SameCycle p₁ p₂ := sameCycle_swap_excise hp1.2 hp2.2 hsame1
  let σ₁ : Perm D := swap d (M.σ d) * M.σ
  let σ₂ : Perm D := M.deleteEdgeSigmaExt d
  have hσ₁_inv : σ₁⁻¹ = swap d (M.σ⁻¹ d) * M.σ⁻¹ := inv_swap_mul_eq M.σ d
  have hσ₂_inv : σ₂⁻¹ = swap d' (σ₁⁻¹ d') * σ₁⁻¹ := inv_swap_mul_eq σ₁ d'
  have hψ₁_eq : ψ₁ = σ₁⁻¹ * (M.α * swap d d') := by
    dsimp only [ψ₁]
    rw [hψ₀_d]
    dsimp only [ψ₀, φ, p₁]
    rw [hσ₁_inv, mul_assoc, mul_assoc]
  have hψ₁_d' : ψ₁ d' = σ₁⁻¹ d' := by rw [hψ₁_eq]; simp [d']
  have hφ_ext_eq : φ_ext = σ₂⁻¹ * (M.α * swap d d') := by
    dsimp only [φ_ext]; rw [hψ₁_d', hψ₁_eq, hσ₂_inv, mul_assoc]
  have hσ₂_d : σ₂ d = d := M.deleteEdgeSigmaExt_fix_d d
  have hσ₂_d' : σ₂ d' = d' := M.deleteEdgeSigmaExt_fix_αd d
  have hφ_ext_d : φ_ext d = d := by
    have h1 : σ₂⁻¹ d = d := by apply σ₂.injective; simpa using hσ₂_d.symm
    rw [hφ_ext_eq, Perm.mul_apply, Perm.mul_apply, swap_apply_left]; simpa [d', M.α_inv] using h1
  have hφ_ext_d' : φ_ext d' = d' := by
    have h1 : σ₂⁻¹ d' = d' := by apply σ₂.injective; simpa using hσ₂_d'.symm
    rw [hφ_ext_eq, Perm.mul_apply, Perm.mul_apply, swap_apply_right]; exact h1
  have hφ_sub : (M.deleteEdge d).φ = φ_ext.subtypePerm (by
      intro z; simp only [ne_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (by rw [h, hφ_ext_d]), fun h => h2 (by rw [h, hφ_ext_d'])⟩,
             fun ⟨h1, h2⟩ => ⟨fun h => h1 (φ_ext.injective (h.trans hφ_ext_d.symm)),
                              fun h => h2 (φ_ext.injective (h.trans hφ_ext_d'.symm))⟩⟩) := by
    ext ⟨z, hz1, hz2⟩
    change ((M.deleteEdge d).σ⁻¹ * (M.deleteEdge d).α) ⟨z, hz1, hz2⟩ = φ_ext z
    rw [hφ_ext_eq]; rfl
  have hsame_M' : (M.deleteEdge d).φ.SameCycle ⟨p₁, hp1⟩ ⟨p₂, hp2⟩ := by
    rw [hφ_sub]
    exact Perm.sameCycle_subtypePerm.mpr hsame2
  exact (M.deleteEdge d).mapReach_of_sameCycle_φ hsame_M'

/-- Exact connected-component count of `M.deleteEdge d`. -/
lemma deleteEdge_numComps_cases (M : DartMap D) (d : D) :
    let M' := M.deleteEdge d
    let p₁ := M.σ⁻¹ d
    let p₂ := M.σ⁻¹ (M.α d)
    ((¬ (p₁ ≠ d ∧ p₁ ≠ M.α d)) ∧ (¬ (p₂ ≠ d ∧ p₂ ≠ M.α d)) → M'.numComps + 1 = M.numComps) ∧
    (((p₁ ≠ d ∧ p₁ ≠ M.α d) ∧ ¬ (p₂ ≠ d ∧ p₂ ≠ M.α d)) → M'.numComps = M.numComps) ∧
    ((¬ (p₁ ≠ d ∧ p₁ ≠ M.α d) ∧ (p₂ ≠ d ∧ p₂ ≠ M.α d)) → M'.numComps = M.numComps) ∧
    (∀ (h₁ : p₁ ≠ d ∧ p₁ ≠ M.α d) (h₂ : p₂ ≠ d ∧ p₂ ≠ M.α d),
      (M'.MapReach ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ → M'.numComps = M.numComps) ∧
      (¬ M'.MapReach ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ → M'.numComps = M.numComps + 1)) := by
  classical
  intro M' p₁ p₂
  let D' := { z : D // z ≠ d ∧ z ≠ M.α d }
  let lift : Finset D' → Finset D := fun s => s.image Subtype.val
  have hlift_inj : Function.Injective lift := finset_image_injective Subtype.val_injective
  let OM := Finset.univ.image M.compSet
  let OM' := Finset.univ.image M'.compSet
  have hd_mem : M.compSet d ∈ OM := Finset.mem_image_of_mem _ (Finset.mem_univ d)
  have hoff : ∀ x : D', ¬ M.MapReach x.1 d → lift (M'.compSet x) = M.compSet x.1 := by
    intro x hnot
    ext z
    simp only [lift, Finset.mem_image, mem_compSet]
    constructor
    · rintro ⟨y, hxy, rfl⟩
      exact deleteEdge_mapReach_imp M d hxy
    · intro hxz
      have hzD' : z ≠ d ∧ z ≠ M.α d := by
        constructor
        · rintro rfl; exact hnot hxz
        · rintro rfl
          exact hnot (M.mapReach_trans hxz (by simpa [M.α_inv] using M.mapReach_α (M.α d)))
      exact ⟨⟨z, hzD'⟩, (deleteEdge_mapReach_off_comp M d hnot).mpr hxz, rfl⟩
  have hp1_reach : M.MapReach p₁ d := M.mapReach_of_sameCycle_σ ⟨1, by simp [p₁]⟩
  have hp2_reach : M.MapReach p₂ d :=
    M.mapReach_trans (M.mapReach_of_sameCycle_σ (y := M.α d) ⟨1, by simp [p₂]⟩)
      (by simpa [M.α_inv] using M.mapReach_α (M.α d))
  have hoff_bij : (OM'.filter fun S => ∃ x ∈ S, ¬ M.MapReach x.1 d).image lift =
      OM.erase (M.compSet d) := by
    ext T
    simp only [Finset.mem_image, Finset.mem_filter, OM', OM, Finset.mem_erase, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨x, rfl⟩, ⟨y, hy, hynot⟩⟩, rfl⟩
      have hxnot : ¬ M.MapReach x.1 d := fun hx =>
        hynot (M.mapReach_trans (M.mapReach_symm (deleteEdge_mapReach_imp M d (mem_compSet.mp hy))) hx)
      rw [hoff x hxnot]
      exact ⟨fun heq => hxnot (compSet_eq_iff.mp heq), x.1, rfl⟩
    · rintro ⟨hne, z, rfl⟩
      have hznot : ¬ M.MapReach z d := fun h => hne (compSet_eq_iff.mpr h)
      have hzD' : z ≠ d ∧ z ≠ M.α d := by
        constructor
        · intro h; rw [h] at hznot; exact hznot (M.mapReach_refl d)
        · intro h; rw [h] at hznot; exact hznot (by simpa [M.α_inv] using M.mapReach_α (M.α d))
      refine ⟨M'.compSet ⟨z, hzD'⟩, ⟨⟨⟨z, hzD'⟩, rfl⟩, ⟨⟨z, hzD'⟩, mem_compSet.mpr (M'.mapReach_refl _), hznot⟩⟩, ?_⟩
      exact hoff ⟨z, hzD'⟩ hznot
  let OM'_off := OM'.filter fun S => ∃ x ∈ S, ¬ M.MapReach x.1 d
  let OM'_on := OM'.filter fun S => ∀ x ∈ S, M.MapReach x.1 d
  have hpart : OM'.card = OM'_off.card + OM'_on.card := by
    have hdisj : Disjoint OM'_off OM'_on := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      obtain ⟨x, hx, hnot⟩ := (Finset.mem_filter.mp h1).2
      exact hnot ((Finset.mem_filter.mp h2).2 x hx)
    have hunion : OM'_off ∪ OM'_on = OM' := by
      ext S
      simp only [OM'_off, OM'_on, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hex : ∃ x ∈ S, ¬ M.MapReach x.1 d
        · exact Or.inl ⟨h, hex⟩
        · push Not at hex; exact Or.inr ⟨h, hex⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hoff_card : OM'_off.card + 1 = OM.card := by
    have h1 : OM'_off.card = (OM'_off.image lift).card := (Finset.card_image_of_injective _ hlift_inj).symm
    rw [h1, hoff_bij, Finset.card_erase_of_mem hd_mem]
    have hpos : 0 < OM.card := Finset.card_pos.mpr ⟨M.compSet d, hd_mem⟩
    omega
  have hon_iff : ∀ S, S ∈ OM'_on ↔ ∃ x : D', M.MapReach x.1 d ∧ S = M'.compSet x := by
    intro S
    simp only [OM'_on, OM', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, hall⟩
      exact ⟨x, hall x (mem_compSet.mpr (M'.mapReach_refl x)), rfl⟩
    · rintro ⟨x, hxd, rfl⟩
      refine ⟨⟨x, rfl⟩, fun y hy => ?_⟩
      exact M.mapReach_trans (M.mapReach_symm (deleteEdge_mapReach_imp M d (mem_compSet.mp hy))) hxd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have hempty : OM'_on = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨x, hxd, _⟩ := (hon_iff S).mp hS
      obtain ⟨w, hw, _⟩ := deleteEdge_in_comp_hits_pred M d hxd
      rcases hw with hw1 | hw2
      · exact h1 (by change M.σ⁻¹ d ≠ d ∧ M.σ⁻¹ d ≠ M.α d; rw [← hw1]; exact w.2)
      · exact h2 (by change M.σ⁻¹ (M.α d) ≠ d ∧ M.σ⁻¹ (M.α d) ≠ M.α d; rw [← hw2]; exact w.2)
    have : OM'_on.card = 0 := by simp [hempty]
    change OM'.card + 1 = OM.card; omega
  · rintro ⟨h1, h2⟩
    have hsing : OM'_on = {M'.compSet ⟨p₁, h1⟩} := by
      ext S
      rw [hon_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hxd, rfl⟩
        obtain ⟨w, hw, hxw⟩ := deleteEdge_in_comp_hits_pred M d hxd
        rcases hw with hw1 | hw2
        · have : w = ⟨p₁, h1⟩ := Subtype.ext hw1
          exact compSet_eq_iff.mpr (this ▸ hxw)
        · exact (h2 (by change M.σ⁻¹ (M.α d) ≠ d ∧ M.σ⁻¹ (M.α d) ≠ M.α d; rw [← hw2]; exact w.2)).elim
      · rintro rfl; exact ⟨⟨p₁, h1⟩, hp1_reach, rfl⟩
    have : OM'_on.card = 1 := by simp [hsing]
    change OM'.card = OM.card; omega
  · rintro ⟨h1, h2⟩
    have hsing : OM'_on = {M'.compSet ⟨p₂, h2⟩} := by
      ext S
      rw [hon_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hxd, rfl⟩
        obtain ⟨w, hw, hxw⟩ := deleteEdge_in_comp_hits_pred M d hxd
        rcases hw with hw1 | hw2
        · exact (h1 (by change M.σ⁻¹ d ≠ d ∧ M.σ⁻¹ d ≠ M.α d; rw [← hw1]; exact w.2)).elim
        · have : w = ⟨p₂, h2⟩ := Subtype.ext hw2
          exact compSet_eq_iff.mpr (this ▸ hxw)
      · rintro rfl; exact ⟨⟨p₂, h2⟩, hp2_reach, rfl⟩
    have : OM'_on.card = 1 := by simp [hsing]
    change OM'.card = OM.card; omega
  · intro h1 h2
    have hpair : OM'_on = {M'.compSet ⟨p₁, h1⟩, M'.compSet ⟨p₂, h2⟩} := by
      ext S
      rw [hon_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hxd, rfl⟩
        obtain ⟨w, hw, hxw⟩ := deleteEdge_in_comp_hits_pred M d hxd
        rcases hw with hw1 | hw2
        · left; have : w = ⟨p₁, h1⟩ := Subtype.ext hw1; exact compSet_eq_iff.mpr (this ▸ hxw)
        · right; have : w = ⟨p₂, h2⟩ := Subtype.ext hw2; exact compSet_eq_iff.mpr (this ▸ hxw)
      · rintro (rfl | rfl)
        · exact ⟨⟨p₁, h1⟩, hp1_reach, rfl⟩
        · exact ⟨⟨p₂, h2⟩, hp2_reach, rfl⟩
    constructor
    · intro hreach
      have heq : M'.compSet ⟨p₁, h1⟩ = M'.compSet ⟨p₂, h2⟩ := compSet_eq_iff.mpr hreach
      have : OM'_on.card = 1 := by simp [hpair, heq]
      change OM'.card = OM.card; omega
    · intro hnot
      have hne : M'.compSet ⟨p₁, h1⟩ ≠ M'.compSet ⟨p₂, h2⟩ := fun h => hnot (compSet_eq_iff.mp h)
      have : OM'_on.card = 2 := by rw [hpair, Finset.card_pair hne]
      change OM'.card = OM.card + 1; omega

/-- Fundamental Monotonicity of Genus under Edge Deletion:
Deleting ANY edge `{d, M.α d}` from ANY finite combinatorial map `M` NEVER increases `2 C - χ`. -/
theorem deleteEdge_genus_le (M : DartMap D) (d : D) :
    2 * ((M.deleteEdge d).numComps : ℤ) - (M.deleteEdge d).eulerChar ≤
    2 * (M.numComps : ℤ) - M.eulerChar := by
  set d' := M.α d
  set p₁ := M.σ⁻¹ d
  set p₂ := M.σ⁻¹ d'
  set σ₁ : Perm D := swap d (M.σ d) * M.σ
  have hne : d ≠ d' := (M.α_no_fix d).symm
  obtain ⟨hV, hE, hF⟩ := M.deleteEdge_counts d
  obtain ⟨hC0, hC1a, hC1b, hC2⟩ := M.deleteEdge_numComps_cases d
  set a₁ : ℤ := if M.σ d = d then 0 else 1
  set a₂ : ℤ := if σ₁ d' = d' then 0 else 1
  set δ : ℤ := if M.φ.SameCycle d d' then 1 else -1
  have hχ : (M.deleteEdge d).eulerChar = M.eulerChar + 2 * a₁ + 2 * a₂ + δ - 3 := by
    simp only [eulerChar]; omega
  by_cases hp1 : p₁ ≠ d ∧ p₁ ≠ d' <;> by_cases hp2 : p₂ ≠ d ∧ p₂ ≠ d'
  · have hσd : M.σ d ≠ d := fun h => hp1.1 (by simpa [p₁] using (congrArg (⇑M.σ⁻¹) h).symm)
    have hσ1d' : σ₁ d' ≠ d' := by
      intro h
      have h1 : M.σ d' ≠ d := fun h0 => hp1.2 (by simpa [p₁] using (congrArg (⇑M.σ⁻¹) h0).symm)
      have h2 : M.σ d' ≠ M.σ d := fun h0 => hne (M.σ.injective h0.symm)
      have h3 : σ₁ d' = M.σ d' := by dsimp only [σ₁]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      rw [h3] at h
      exact hp2.2 (by simpa [p₂] using (congrArg (⇑M.σ⁻¹) h).symm)
    have ha1 : a₁ = 1 := by simp [a₁, hσd]
    have ha2 : a₂ = 1 := by simp [a₂, hσ1d']
    by_cases hreach : (M.deleteEdge d).MapReach ⟨p₁, hp1⟩ ⟨p₂, hp2⟩
    · have hC := (hC2 hp1 hp2).1 hreach
      have hδ : δ = 1 ∨ δ = -1 := by dsimp only [δ]; split_ifs <;> simp
      omega
    · have hC := (hC2 hp1 hp2).2 hreach
      have hsame_φ : M.φ.SameCycle d d' := by
        by_contra hnot
        exact hreach (M.deleteEdge_not_sameCycle_φ_imp_reach d hp1 hp2 hnot)
      have hδ : δ = 1 := by simp [δ, hsame_φ]
      omega
  · have hC := hC1a ⟨hp1, hp2⟩
    have hσd : M.σ d ≠ d := fun h => hp1.1 (by simpa [p₁] using (congrArg (⇑M.σ⁻¹) h).symm)
    have ha1 : a₁ = 1 := by simp [a₁, hσd]
    have hp2_or : p₂ = d ∨ p₂ = d' := by tauto
    rcases hp2_or with hp2d | hp2d'
    · have hσd_eq : M.σ d = d' := by simpa [p₂] using (congrArg (⇑M.σ) hp2d).symm
      have hσd'_ne_d : M.σ d' ≠ d := fun h => hp1.2 (by simpa [p₁] using (congrArg (⇑M.σ⁻¹) h).symm)
      have hσd'_ne_d' : M.σ d' ≠ d' := fun h => hne (M.σ.injective (hσd_eq.trans h.symm))
      have hσ1d' : σ₁ d' ≠ d' := by
        dsimp only [σ₁]; rw [Perm.mul_apply, hσd_eq, swap_apply_of_ne_of_ne hσd'_ne_d hσd'_ne_d']
        exact hσd'_ne_d'
      have ha2 : a₂ = 1 := by simp [a₂, hσ1d']
      have hδ : δ = 1 ∨ δ = -1 := by dsimp only [δ]; split_ifs <;> simp
      omega
    · have hσd'_eq : M.σ d' = d' := by simpa [p₂] using (congrArg (⇑M.σ) hp2d').symm
      have hσ1d' : σ₁ d' = d' := by
        dsimp only [σ₁]; rw [Perm.mul_apply, hσd'_eq]
        have h1 : d' ≠ d := hne.symm
        have h2 : d' ≠ M.σ d := fun h => hne (M.σ.injective (h.symm.trans hσd'_eq.symm))
        rw [swap_apply_of_ne_of_ne h1 h2]
      have ha2 : a₂ = 0 := by simp [a₂, hσ1d']
      have hsame_φ : M.φ.SameCycle d d' := ⟨1, by simpa [φ, p₂] using hp2d'⟩
      have hδ : δ = 1 := by simp [δ, hsame_φ]
      omega
  · have hC := hC1b ⟨hp1, hp2⟩
    have hp1_or : p₁ = d ∨ p₁ = d' := by tauto
    rcases hp1_or with hp1d | hp1d'
    · have hσd_eq : M.σ d = d := by simpa [p₁] using (congrArg (⇑M.σ) hp1d).symm
      have ha1 : a₁ = 0 := by simp [a₁, hσd_eq]
      have hσ1d' : σ₁ d' ≠ d' := by
        have h1 : σ₁ = M.σ := by ext z; simp [σ₁, hσd_eq]
        rw [h1]
        intro h; exact hp2.2 (by simpa [p₂] using (congrArg (⇑M.σ⁻¹) h).symm)
      have ha2 : a₂ = 1 := by simp [a₂, hσ1d']
      have hsame_φ : M.φ.SameCycle d d' :=
        Perm.SameCycle.symm ⟨1, by simpa [φ, d', M.α_inv, p₁] using hp1d⟩
      have hδ : δ = 1 := by simp [δ, hsame_φ]
      omega
    · have hσd'_eq : M.σ d' = d := by simpa [p₁] using (congrArg (⇑M.σ) hp1d').symm
      have hσd_ne_d : M.σ d ≠ d := fun h => hne (M.σ.injective (h.trans hσd'_eq.symm))
      have hσd_ne_d' : M.σ d ≠ d' := fun h => hp2.1 (by simpa [p₂] using (congrArg (⇑M.σ⁻¹) h).symm)
      have ha1 : a₁ = 1 := by simp [a₁, hσd_ne_d]
      have hσ1d' : σ₁ d' ≠ d' := by
        dsimp only [σ₁]; rw [Perm.mul_apply, hσd'_eq, swap_apply_left]; exact hσd_ne_d'
      have ha2 : a₂ = 1 := by simp [a₂, hσ1d']
      have hδ : δ = 1 ∨ δ = -1 := by dsimp only [δ]; split_ifs <;> simp
      omega
  · have hC := hC0 ⟨hp1, hp2⟩
    have hp1_or : p₁ = d ∨ p₁ = d' := by tauto
    have hp2_or : p₂ = d ∨ p₂ = d' := by tauto
    rcases hp1_or with hp1d | hp1d' <;> rcases hp2_or with hp2d | hp2d'
    · exact (hne (M.σ⁻¹.injective (hp1d.trans hp2d.symm))).elim
    · have hσd_eq : M.σ d = d := by simpa [p₁] using (congrArg (⇑M.σ) hp1d).symm
      have hσd'_eq : M.σ d' = d' := by simpa [p₂] using (congrArg (⇑M.σ) hp2d').symm
      have ha1 : a₁ = 0 := by simp [a₁, hσd_eq]
      have ha2 : a₂ = 0 := by
        have h1 : σ₁ = M.σ := by ext z; simp [σ₁, hσd_eq]
        simp [a₂, h1, hσd'_eq]
      have hsame_φ : M.φ.SameCycle d d' := ⟨1, by simpa [φ, p₂] using hp2d'⟩
      have hδ : δ = 1 := by simp [δ, hsame_φ]
      omega
    · have hσd'_eq : M.σ d' = d := by simpa [p₁] using (congrArg (⇑M.σ) hp1d').symm
      have hσd_eq : M.σ d = d' := by simpa [p₂] using (congrArg (⇑M.σ) hp2d).symm
      have ha1 : a₁ = 1 := by simp [a₁, hσd_eq, hne.symm]
      have ha2 : a₂ = 0 := by
        have h1 : σ₁ d' = d' := by dsimp only [σ₁]; rw [Perm.mul_apply, hσd'_eq, hσd_eq, swap_apply_left]
        simp [a₂, h1]
      have hφ_d : M.φ d = d := by simpa [φ, p₂] using hp2d
      have hnot_φ : ¬ M.φ.SameCycle d d' := by
        intro h
        obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
        have hpow : ∀ j : ℕ, (M.φ ^ j) d = d := by
          intro j
          induction j with
          | zero => simp
          | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hφ_d]
        exact hne ((hpow k).symm.trans hk)
      have hδ : δ = -1 := by simp [δ, hnot_φ]
      omega
    · exact (hne (M.σ⁻¹.injective (hp1d'.trans hp2d'.symm))).elim

/-- **Euler's Genus Inequality**: For EVERY finite combinatorial map `M`, `|V| - |E| + |F| ≤ 2 C`. -/
theorem euler_ineq : ∀ (n : ℕ) {D : Type*} [Fintype D] [DecidableEq D] (M : DartMap D),
    Fintype.card D = n → M.eulerChar ≤ 2 * (M.numComps : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D _ _ M hcard
    by_cases hne : Nonempty D
    · obtain ⟨d⟩ := hne
      have hlt : Fintype.card { x : D // x ≠ d ∧ x ≠ M.α d } < n := by
        classical
        rw [Fintype.card_subtype]
        have hcompl : (Finset.univ.filter fun x : D => x ≠ d ∧ x ≠ M.α d) =
            Finset.univ \ {d, M.α d} := by ext x; simp
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_pair (M.α_no_fix d).symm]
        have hge : 2 ≤ Fintype.card D := by
          have := Finset.card_le_univ ({d, M.α d} : Finset D)
          rwa [Finset.card_pair (M.α_no_fix d).symm] at this
        omega
      have hih : (M.deleteEdge d).eulerChar ≤ 2 * ((M.deleteEdge d).numComps : ℤ) :=
        ih _ hlt (M.deleteEdge d) rfl
      have hmono := M.deleteEdge_genus_le d
      omega
    · have : IsEmpty D := not_nonempty_iff.mp hne
      have hV : M.numVerts = 0 := numOrbits_eq_zero_of_isEmpty M.σ
      have hE : M.numEdges = 0 := numOrbits_eq_zero_of_isEmpty M.α
      have hF : M.numFaces = 0 := numOrbits_eq_zero_of_isEmpty M.φ
      have hC : M.numComps = 0 := by
        classical simp [numComps, Finset.univ_eq_empty]
      simp [eulerChar, hV, hE, hF, hC]

lemma isGenusZero_le (M : DartMap D) : M.eulerChar ≤ 2 * (M.numComps : ℤ) :=
  euler_ineq (Fintype.card D) M rfl

/-- **Submap Genus-0 Closure**: Deleting any edge from a genus-0 map yields a genus-0 map! -/
theorem IsGenusZero.deleteEdge {M : DartMap D} (hG : M.IsGenusZero) (d : D) :
    (M.deleteEdge d).IsGenusZero := by
  have h1 := (M.deleteEdge d).isGenusZero_le
  have h2 := M.deleteEdge_genus_le d
  unfold IsGenusZero at hG ⊢
  omega

/-- **Exact Bridge–Face Duality in Genus-0 Maps**:
In a genus-0 combinatorial map `M`, if `p₁ = M.σ⁻¹ d` and `p₂ = M.σ⁻¹ (M.α d)` both lie in `D'`,
then `d` and `M.α d` lie in the SAME face (`M.φ.SameCycle d (M.α d)`) iff deleting `{d, M.α d}`
disconnects `p₁` and `p₂` (`¬ (M.deleteEdge d).MapReach p₁ p₂`). -/
theorem IsGenusZero.sameCycle_φ_iff_separates {M : DartMap D} (hG : M.IsGenusZero) (d : D)
    (hp1 : M.σ⁻¹ d ≠ d ∧ M.σ⁻¹ d ≠ M.α d)
    (hp2 : M.σ⁻¹ (M.α d) ≠ d ∧ M.σ⁻¹ (M.α d) ≠ M.α d) :
    M.φ.SameCycle d (M.α d) ↔
      ¬ (M.deleteEdge d).MapReach ⟨M.σ⁻¹ d, hp1⟩ ⟨M.σ⁻¹ (M.α d), hp2⟩ := by
  constructor
  · intro hsame hreach
    have hne : d ≠ M.α d := (M.α_no_fix d).symm
    obtain ⟨hV, hE, hF⟩ := M.deleteEdge_counts d
    have hC := ((M.deleteEdge_numComps_cases d).2.2.2 hp1 hp2).1 hreach
    have hσd : M.σ d ≠ d := fun h => hp1.1 (by simpa using (congrArg (⇑M.σ⁻¹) h).symm)
    have hσ1d' : (swap d (M.σ d) * M.σ) (M.α d) ≠ M.α d := by
      intro h
      have h1 : M.σ (M.α d) ≠ d := fun h0 => hp1.2 (by simpa using (congrArg (⇑M.σ⁻¹) h0).symm)
      have h2 : M.σ (M.α d) ≠ M.σ d := fun h0 => hne (M.σ.injective h0.symm)
      have h3 : (swap d (M.σ d) * M.σ) (M.α d) = M.σ (M.α d) := by
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      rw [h3] at h
      exact hp2.2 (by simpa using (congrArg (⇑M.σ⁻¹) h).symm)
    have hG' := hG.deleteEdge d
    simp only [IsGenusZero, eulerChar, hσd, hσ1d', hsame, ↓reduceIte] at hV hE hF hG hG'
    omega
  · intro hnot_reach
    by_contra hnot_φ
    exact hnot_reach (M.deleteEdge_not_sameCycle_φ_imp_reach d hp1 hp2 hnot_φ)

end DartMap

end DartMapDef

end OuterplanarPartition
