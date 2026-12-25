import OuterplanarPartition.DartMap

/-!
# Combinatorial Map Operations: Component Restriction, Cycle Unzipping (Discrete Jordan Curve), and Edge Insertion

Built directly on top of `OuterplanarPartition.DartMap`, this module provides:
1. `DartMap.equivCongr` count preservation and `DartMap.restrictClosed` (splitting a genus-0 map
   along any `(α, σ)`-closed predicate preserves `IsGenusZero` on each part).
2. `DartMap.unzipCycle`: given a connected genus-0 map `M` and a simple dart cycle `γ` of length
   `L ≥ 3`, unzips `M` along `γ` via `L` disjoint 4-cycles, proving the **Discrete Jordan Curve
   Theorem** (`unzipCycle_jordan`): `M_unzip` has `χ = 4`, `C = 2`, and splits cleanly into two
   connected genus-0 maps `M_int` and `M_ext` whose faces partition `M`'s faces plus the two new
   length-`L` boundary faces.
3. `DartMap.insertEdge` (both face-splitting chords and component-bridging edges) and
   `DartMap.insertLeaf` (attaching a pendant vertex inside a face), proved cleanly via
   `deleteEdge_counts` and `equivCongr`.
-/

namespace OuterplanarPartition

open Equiv

section PermHelpers

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Left-multiplication merging lemma: if `¬ π.SameCycle x y`, then `swap x y * π` merges the
orbits of `x` and `y` and decreases `numOrbits` by `1`. -/
lemma swap_mul_merge {π : Perm D} {x y : D} (hnot : ¬ π.SameCycle x y) :
    (swap x y * π).SameCycle x y ∧ numOrbits (swap x y * π) + 1 = numOrbits π := by
  have hconj : swap x y * π = π⁻¹ * (π * swap x y) * (π⁻¹)⁻¹ := by group
  have hm := perm_mul_swap_merge hnot
  refine ⟨?_, ?_⟩
  · rw [hconj, Perm.sameCycle_conj]
    have hx : π.SameCycle (π x) x := (Perm.SameCycle.symm ⟨1, rfl⟩)
    -- Direct check: `(π * swap x y).SameCycle (π x) (π y)`
    have h1 : (π * swap x y) y = π x := by simp
    have h2 : (π * swap x y) x = π y := by simp
    have hs1 : (π * swap x y).SameCycle y (π x) := ⟨1, by simp⟩
    have hs2 : (π * swap x y).SameCycle x (π y) := ⟨1, by simp⟩
    exact (hs1.symm.trans hm.1.symm).trans hs2
  · rw [hconj, numOrbits_conj]
    exact hm.2

/-- If `π` preserves `P : D → Prop`, then `numOrbits π` equals the sum of `numOrbits` on `{x // P x}`
and `{x // ¬ P x}`. -/
lemma numOrbits_split_closed (π : Perm D) (P : D → Prop) [DecidablePred P]
    (hP : ∀ x, P (π x) ↔ P x) :
    let hNotP : ∀ x, (¬ P (π x)) ↔ (¬ P x) := fun x => not_congr (hP x)
    numOrbits π = numOrbits (π.subtypePerm hP) +
      numOrbits (π.subtypePerm (p := fun x => ¬ P x) hNotP) := by
  classical
  intro hNotP
  let π₁ := π.subtypePerm hP
  let π₂ := π.subtypePerm (p := fun x => ¬ P x) hNotP
  have hP_same : ∀ x y, π.SameCycle x y → (P x ↔ P y) := by
    intro x y hxy
    obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ', Perm.mul_apply, hP]; exact ih
  let lift₁ : Finset { x // P x } → Finset D := fun s => s.image Subtype.val
  let lift₂ : Finset { x // ¬ P x } → Finset D := fun s => s.image Subtype.val
  have hlift₁_inj : Function.Injective lift₁ := finset_image_injective Subtype.val_injective
  have hlift₂_inj : Function.Injective lift₂ := finset_image_injective Subtype.val_injective
  have horb₁ : ∀ x : { x // P x }, orbitSet π x.1 = lift₁ (orbitSet π₁ x) := fun x => by
    ext y
    simp only [lift₁, Finset.mem_image, mem_orbitSet]
    constructor
    · intro hxy
      have hy : P y := (hP_same x.1 y hxy).mp x.2
      exact ⟨⟨y, hy⟩, Perm.sameCycle_subtypePerm.mpr hxy, rfl⟩
    · rintro ⟨a, hxa, rfl⟩
      exact Perm.sameCycle_subtypePerm.mp hxa
  have horb₂ : ∀ x : { x // ¬ P x }, orbitSet π x.1 = lift₂ (orbitSet π₂ x) := fun x => by
    ext y
    simp only [lift₂, Finset.mem_image, mem_orbitSet]
    constructor
    · intro hxy
      have hy : ¬ P y := fun h => x.2 ((hP_same x.1 y hxy).mpr h)
      exact ⟨⟨y, hy⟩, Perm.sameCycle_subtypePerm.mpr hxy, rfl⟩
    · rintro ⟨a, hxa, rfl⟩
      exact Perm.sameCycle_subtypePerm.mp hxa
  let S₁ := (Finset.univ.image (orbitSet π₁)).image lift₁
  let S₂ := (Finset.univ.image (orbitSet π₂)).image lift₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    rcases Finset.mem_image.mp hT₁ with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨B, hB, hAB⟩
    rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
    have hx_in : x.1 ∈ lift₂ (orbitSet π₂ y) := by
      rw [hAB]; exact Finset.mem_image_of_mem Subtype.val (mem_orbitSet_self π₁ x)
    rcases Finset.mem_image.mp hx_in with ⟨z, _, hzx⟩
    exact z.2 (hzx ▸ x.2)
  have hunion : Finset.univ.image (orbitSet π) = S₁ ∪ S₂ := by
    ext T
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : P x
      · left; exact ⟨orbitSet π₁ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (horb₁ ⟨x, hx⟩).symm⟩
      · right; exact ⟨orbitSet π₂ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (horb₂ ⟨x, hx⟩).symm⟩
    · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact ⟨x.1, horb₁ x⟩
      · exact ⟨x.1, horb₂ x⟩
  simp only [numOrbits]
  rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hlift₁_inj,
      Finset.card_image_of_injective _ hlift₂_inj]

/-- If `π` is transitive on a nonempty finite type `D`, then `numOrbits π = 1`. -/
lemma numOrbits_eq_one_of_transitive [Nonempty D] {π : Perm D}
    (htrans : ∀ x y : D, π.SameCycle x y) : numOrbits π = 1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty D›
  have hsing : Finset.univ.image (orbitSet π) = {orbitSet π x₀} := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩; exact orbitSet_eq_iff.mpr (htrans x x₀)
    · rintro rfl; exact ⟨x₀, rfl⟩
  simp [numOrbits, hsing]

/-- Number of orbits of a disjoint sum permutation `sumCongr π₁ π₂`. -/
lemma numOrbits_sumCongr {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (π₁ : Perm D₁) (π₂ : Perm D₂) :
    numOrbits (Equiv.Perm.sumCongr π₁ π₂) = numOrbits π₁ + numOrbits π₂ := by
  have hP : ∀ z : D₁ ⊕ D₂, Sum.isLeft (Equiv.Perm.sumCongr π₁ π₂ z) = true ↔ Sum.isLeft z = true := by
    rintro (x | y) <;> simp
  have hsplit := numOrbits_split_closed (Equiv.Perm.sumCongr π₁ π₂) (fun z => z.isLeft = true) hP
  let e₁ : D₁ ≃ { z : D₁ ⊕ D₂ // z.isLeft = true } :=
    { toFun := fun x => ⟨Sum.inl x, rfl⟩
      invFun := fun ⟨z, hz⟩ => match z, hz with | Sum.inl x, _ => x
      left_inv := fun _ => rfl
      right_inv := fun ⟨z, hz⟩ => by cases z with | inl x => rfl | inr y => simp at hz }
  let e₂ : D₂ ≃ { z : D₁ ⊕ D₂ // ¬ (z.isLeft = true) } :=
    { toFun := fun y => ⟨Sum.inr y, by simp⟩
      invFun := fun ⟨z, hz⟩ => match z, hz with | Sum.inr y, _ => y
      left_inv := fun _ => rfl
      right_inv := fun ⟨z, hz⟩ => by cases z with | inl x => simp at hz | inr y => rfl }
  have hc₁ : e₁.permCongr π₁ = (Equiv.Perm.sumCongr π₁ π₂).subtypePerm hP := by
    ext ⟨z, hz⟩; cases z with | inl x => rfl | inr y => simp at hz
  have hc₂ : e₂.permCongr π₂ =
      (Equiv.Perm.sumCongr π₁ π₂).subtypePerm (p := fun z => ¬ (z.isLeft = true)) (fun z => not_congr (hP z)) := by
    ext ⟨z, hz⟩; cases z with | inl x => simp at hz | inr y => rfl
  rw [hsplit, ← hc₁, ← hc₂, numOrbits_permCongr, numOrbits_permCongr]

/-- A single 4-cycle `ρ = swap a l * swap l d * swap d r` applied to a permutation `π` where
`l, r` are fixed points and `a, d` lie in the same cycle reduces `numOrbits` by `1`! -/
lemma numOrbits_fourCycle_mul {π : Perm D} {a d l r : D}
    (_had : a ≠ d) (hal : a ≠ l) (har : a ≠ r) (hdl : d ≠ l) (hdr : d ≠ r) (hlr : l ≠ r)
    (hl_fix : π l = l) (hr_fix : π r = r) (hsame : π.SameCycle a d) :
    let ρ := swap a l * swap l d * swap d r
    numOrbits (ρ * π) + 1 = numOrbits π := by
  intro ρ
  have hfix_not : ∀ (ψ : Perm D) (x y : D), ψ x = x → x ≠ y → ¬ ψ.SameCycle x y := by
    intro ψ x y hfx hxy hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    have hpow : ∀ j : ℕ, (ψ ^ j) x = x := by
      intro j; induction j with
      | zero => simp
      | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hfx]
    exact hxy ((hpow k).symm.trans hk)
  have hnot_dr : ¬ π.SameCycle d r := fun h => hfix_not π r d hr_fix hdr.symm h.symm
  have hm1 := swap_mul_merge hnot_dr
  let π₁ := swap d r * π
  have hπ₁_l : π₁ l = l := by
    dsimp only [π₁]; rw [Perm.mul_apply, hl_fix, swap_apply_of_ne_of_ne hdl.symm hlr]
  have hnot_ld : ¬ π₁.SameCycle l d := hfix_not π₁ l d hπ₁_l hdl.symm
  have hm2 := swap_mul_merge hnot_ld
  let π₂ := swap l d * π₁
  have hsame_ad1 : π₁.SameCycle a d := by
    obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
    suffices ∀ m : ℕ, ∀ c : D, c ≠ r → (π ^ m) c = d → π₁.SameCycle c d from this k a har hk
    intro m
    induction m with
    | zero => intro c _ h; exact (by simpa using h : c = d) ▸ Perm.SameCycle.rfl
    | succ m ih =>
      intro c hcr hcd
      have hπc_ne_r : π c ≠ r := fun h => hcr (π.injective (h.trans hr_fix.symm))
      by_cases hπc_d : π c = d
      · have h1 : π₁ c = r := by dsimp only [π₁]; rw [Perm.mul_apply, hπc_d, swap_apply_left]
        exact Perm.SameCycle.trans ⟨1, by simpa using h1⟩ hm1.1.symm
      · have h1 : π₁ c = π c := by
          dsimp only [π₁]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hπc_d hπc_ne_r]
        have hrest : (π ^ m) (π c) = d := by rw [← Perm.mul_apply, ← pow_succ]; exact hcd
        exact Perm.SameCycle.trans ⟨1, by simpa using h1⟩ (ih (π c) hπc_ne_r hrest)
  have hsame_ad2 : π₂.SameCycle a d := by
    obtain ⟨k, hk⟩ := hsame_ad1.exists_nat_pow_eq
    suffices ∀ m : ℕ, ∀ c : D, c ≠ l → (π₁ ^ m) c = d → π₂.SameCycle c d from this k a hal hk
    intro m
    induction m with
    | zero => intro c _ h; exact (by simpa using h : c = d) ▸ Perm.SameCycle.rfl
    | succ m ih =>
      intro c hcl hcd
      have hπc_ne_l : π₁ c ≠ l := fun h => hcl (π₁.injective (h.trans hπ₁_l.symm))
      by_cases hπc_d : π₁ c = d
      · have h1 : π₂ c = l := by dsimp only [π₂]; rw [Perm.mul_apply, hπc_d, swap_apply_right]
        exact Perm.SameCycle.trans ⟨1, by simpa using h1⟩ hm2.1
      · have h1 : π₂ c = π₁ c := by
          dsimp only [π₂]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hπc_ne_l hπc_d]
        have hrest : (π₁ ^ m) (π₁ c) = d := by rw [← Perm.mul_apply, ← pow_succ]; exact hcd
        exact Perm.SameCycle.trans ⟨1, by simpa using h1⟩ (ih (π₁ c) hπc_ne_l hrest)
  have hsame_al2 : π₂.SameCycle a l := hsame_ad2.trans hm2.1.symm
  have hsplit := numOrbits_swap_mul_sameCycle hal hsame_al2
  have heq : ρ * π = swap a l * π₂ := by simp [ρ, π₂, π₁, mul_assoc]
  rw [heq]
  have h1 := hm1.2
  have h2 := hm2.2
  change numOrbits π₁ + 1 = numOrbits π at h1
  change numOrbits π₂ + 1 = numOrbits π₁ at h2
  omega

end PermHelpers

namespace DartMap

section EquivAndRestrict

variable {D D₁ D₂ : Type*} [Fintype D] [DecidableEq D]
  [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂]

lemma equivCongr_φ (e : D₁ ≃ D₂) (M : DartMap D₁) :
    (M.equivCongr e).φ = e.permCongr M.φ := by
  ext y
  have hinv : (e.permCongr M.σ)⁻¹ = e.permCongr M.σ⁻¹ := by
    ext z; apply (e.permCongr M.σ).injective; simp
  simp [equivCongr, φ, hinv]

lemma equivCongr_mapReach (e : D₁ ≃ D₂) (M : DartMap D₁) (x y : D₁) :
    (M.equivCongr e).MapReach (e x) (e y) ↔ M.MapReach x y := by
  constructor
  · intro h
    have hgen : ∀ a b : D₂, (M.equivCongr e).MapReach a b → M.MapReach (e.symm a) (e.symm b) := by
      intro a b hab
      induction hab with
      | refl => exact M.mapReach_refl _
      | @tail u v _ huv ih =>
        refine M.mapReach_trans ih ?_
        rcases huv with rfl | rfl
        · simpa [equivCongr] using M.mapReach_α (e.symm u)
        · simpa [equivCongr] using M.mapReach_σ (e.symm u)
    simpa using hgen (e x) (e y) h
  · intro h
    induction h with
    | refl => exact (M.equivCongr e).mapReach_refl _
    | @tail u v _ huv ih =>
      refine (M.equivCongr e).mapReach_trans ih ?_
      rcases huv with rfl | rfl
      · simpa [equivCongr] using (M.equivCongr e).mapReach_α (e u)
      · simpa [equivCongr] using (M.equivCongr e).mapReach_σ (e u)

lemma equivCongr_counts (e : D₁ ≃ D₂) (M : DartMap D₁) :
    (M.equivCongr e).numVerts = M.numVerts ∧
    (M.equivCongr e).numEdges = M.numEdges ∧
    (M.equivCongr e).numFaces = M.numFaces ∧
    (M.equivCongr e).numComps = M.numComps := by
  classical
  refine ⟨numOrbits_permCongr e M.σ, numOrbits_permCongr e M.α, ?_, ?_⟩
  · rw [numFaces, equivCongr_φ, numOrbits_permCongr]; rfl
  · simp only [numComps]
    let img : Finset D₁ → Finset D₂ := fun s => s.image e
    have himg_inj : Function.Injective img := finset_image_injective e.injective
    have hcomp_img : ∀ x : D₁, (M.equivCongr e).compSet (e x) = img (M.compSet x) := fun x => by
      ext y
      simp only [img, Finset.mem_image, mem_compSet]
      constructor
      · intro hy
        exact ⟨e.symm y, (M.equivCongr_mapReach e x (e.symm y)).mp (by simpa using hy), by simp⟩
      · rintro ⟨a, ha, rfl⟩
        exact (M.equivCongr_mapReach e x a).mpr ha
    have hmap : Finset.univ.image (M.equivCongr e).compSet =
        (Finset.univ.image M.compSet).image img := by
      ext S
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨M.compSet (e.symm y), ⟨e.symm y, rfl⟩, by simpa using (hcomp_img (e.symm y)).symm⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨e x, hcomp_img x⟩
    rw [hmap, Finset.card_image_of_injective _ himg_inj]

lemma equivCongr_isGenusZero (e : D₁ ≃ D₂) (M : DartMap D₁) :
    (M.equivCongr e).IsGenusZero ↔ M.IsGenusZero := by
  obtain ⟨hV, hE, hF, hC⟩ := M.equivCongr_counts e
  simp only [IsGenusZero, eulerChar, hV, hE, hF, hC]

/-- Restrict a combinatorial map `M` to an `(α, σ)`-closed predicate `P : D → Prop`. -/
def restrictClosed (M : DartMap D) (P : D → Prop) [DecidablePred P]
    (hα : ∀ d, P (M.α d) ↔ P d) (hσ : ∀ d, P (M.σ d) ↔ P d) :
    DartMap { d : D // P d } where
  α := M.α.subtypePerm hα
  σ := M.σ.subtypePerm hσ
  α_inv d := Subtype.ext (M.α_inv d.1)
  α_no_fix d h := M.α_no_fix d.1 (congrArg Subtype.val h)

lemma restrictClosed_φ_val (M : DartMap D) (P : D → Prop) [DecidablePred P]
    (hα : ∀ d, P (M.α d) ↔ P d) (hσ : ∀ d, P (M.σ d) ↔ P d) (x : { d : D // P d }) :
    ((M.restrictClosed P hα hσ).φ x).1 = M.φ x.1 := by
  change ((M.σ.subtypePerm hσ)⁻¹ (M.α.subtypePerm hα x)).1 = M.σ⁻¹ (M.α x.1)
  apply M.σ.injective
  simp

lemma restrictClosed_mapReach_iff (M : DartMap D) (P : D → Prop) [DecidablePred P]
    (hα : ∀ d, P (M.α d) ↔ P d) (hσ : ∀ d, P (M.σ d) ↔ P d)
    (x y : { d : D // P d }) :
    (M.restrictClosed P hα hσ).MapReach x y ↔ M.MapReach x.1 y.1 := by
  constructor
  · intro h
    induction h with
    | refl => exact M.mapReach_refl x.1
    | @tail b c _ hbc ih =>
      refine M.mapReach_trans ih ?_
      rcases hbc with rfl | rfl
      · exact M.mapReach_α b.1
      · exact M.mapReach_σ b.1
  · intro h
    suffices ∀ a b : D, M.MapReach a b → ∀ (ha : P a) (hb : P b),
        (M.restrictClosed P hα hσ).MapReach ⟨a, ha⟩ ⟨b, hb⟩ from this x.1 y.1 h x.2 y.2
    intro a b hab
    induction hab with
    | refl => intro ha hb; exact (M.restrictClosed P hα hσ).mapReach_refl _
    | @tail u v huv huv_step ih =>
      intro ha hv
      have hu : P u := by
        rcases huv_step with rfl | rfl
        · exact (hα u).mp hv
        · exact (hσ u).mp hv
      refine (M.restrictClosed P hα hσ).mapReach_trans (ih ha hu) ?_
      rcases huv_step with rfl | rfl
      · exact (M.restrictClosed P hα hσ).mapReach_α ⟨u, hu⟩
      · exact (M.restrictClosed P hα hσ).mapReach_σ ⟨u, hu⟩

/-- Splitting a map along an `(α, σ)`-closed predicate `P` additively splits `V, E, F, C` and
preserves `IsGenusZero` on BOTH parts! -/
theorem restrictClosed_split (M : DartMap D) (P : D → Prop) [DecidablePred P]
    (hα : ∀ d, P (M.α d) ↔ P d) (hσ : ∀ d, P (M.σ d) ↔ P d) :
    let hα' : ∀ d, (¬ P (M.α d)) ↔ (¬ P d) := fun d => not_congr (hα d)
    let hσ' : ∀ d, (¬ P (M.σ d)) ↔ (¬ P d) := fun d => not_congr (hσ d)
    let M₁ := M.restrictClosed P hα hσ
    let M₂ := M.restrictClosed (fun d => ¬ P d) hα' hσ'
    M.numVerts = M₁.numVerts + M₂.numVerts ∧
    M.numEdges = M₁.numEdges + M₂.numEdges ∧
    M.numFaces = M₁.numFaces + M₂.numFaces ∧
    M.numComps = M₁.numComps + M₂.numComps ∧
    (M.IsGenusZero → M₁.IsGenusZero ∧ M₂.IsGenusZero) := by
  classical
  intro hα' hσ' M₁ M₂
  have hφ : ∀ d, P (M.φ d) ↔ P d := fun d => by
    have hσinv : ∀ z, P (M.σ⁻¹ z) ↔ P z := fun z => by
      simpa using (hσ (M.σ⁻¹ z)).symm
    exact (hσinv (M.α d)).trans (hα d)
  have hV : M.numVerts = M₁.numVerts + M₂.numVerts := numOrbits_split_closed M.σ P hσ
  have hE : M.numEdges = M₁.numEdges + M₂.numEdges := numOrbits_split_closed M.α P hα
  have hF : M.numFaces = M₁.numFaces + M₂.numFaces := by
    have h := numOrbits_split_closed M.φ P hφ
    have h1 : M₁.φ = M.φ.subtypePerm hφ := by ext x; exact M.restrictClosed_φ_val P hα hσ x
    have h2 : M₂.φ = M.φ.subtypePerm (fun d => not_congr (hφ d)) := by
      ext x; exact M.restrictClosed_φ_val (fun d => ¬ P d) hα' hσ' x
    simp only [numFaces, h1, h2]; exact h
  have hC : M.numComps = M₁.numComps + M₂.numComps := by
    have hP_reach : ∀ x y, M.MapReach x y → (P x ↔ P y) := by
      intro x y hxy
      induction hxy with
      | refl => rfl
      | @tail b c _ hbc ih =>
        rw [ih]; rcases hbc with rfl | rfl
        · exact (hα b).symm
        · exact (hσ b).symm
    let lift₁ : Finset { d : D // P d } → Finset D := fun s => s.image Subtype.val
    let lift₂ : Finset { d : D // ¬ P d } → Finset D := fun s => s.image Subtype.val
    have hlift₁_inj : Function.Injective lift₁ := finset_image_injective Subtype.val_injective
    have hlift₂_inj : Function.Injective lift₂ := finset_image_injective Subtype.val_injective
    have hcomp₁ : ∀ x : { d : D // P d }, M.compSet x.1 = lift₁ (M₁.compSet x) := fun x => by
      ext y; simp only [lift₁, Finset.mem_image, mem_compSet]
      constructor
      · intro hxy
        exact ⟨⟨y, (hP_reach x.1 y hxy).mp x.2⟩,
          (M.restrictClosed_mapReach_iff P hα hσ x _).mpr hxy, rfl⟩
      · rintro ⟨a, hxa, rfl⟩; exact (M.restrictClosed_mapReach_iff P hα hσ x a).mp hxa
    have hcomp₂ : ∀ x : { d : D // ¬ P d }, M.compSet x.1 = lift₂ (M₂.compSet x) := fun x => by
      ext y; simp only [lift₂, Finset.mem_image, mem_compSet]
      constructor
      · intro hxy
        exact ⟨⟨y, fun h => x.2 ((hP_reach x.1 y hxy).mpr h)⟩,
          (M.restrictClosed_mapReach_iff (fun d => ¬ P d) hα' hσ' x _).mpr hxy, rfl⟩
      · rintro ⟨a, hxa, rfl⟩; exact (M.restrictClosed_mapReach_iff (fun d => ¬ P d) hα' hσ' x a).mp hxa
    let S₁ := (Finset.univ.image M₁.compSet).image lift₁
    let S₂ := (Finset.univ.image M₂.compSet).image lift₂
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rcases Finset.mem_image.mp hT₁ with ⟨_, hA, rfl⟩
      rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hT₂ with ⟨_, hB, hAB⟩
      rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
      have hx_in : x.1 ∈ lift₂ (M₂.compSet y) := by
        rw [hAB]; exact Finset.mem_image_of_mem Subtype.val (mem_compSet.mpr (M₁.mapReach_refl x))
      rcases Finset.mem_image.mp hx_in with ⟨z, _, hzx⟩
      exact z.2 (hzx ▸ x.2)
    have hunion : Finset.univ.image M.compSet = S₁ ∪ S₂ := by
      ext T
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : P x
        · left; exact ⟨M₁.compSet ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (hcomp₁ ⟨x, hx⟩).symm⟩
        · right; exact ⟨M₂.compSet ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (hcomp₂ ⟨x, hx⟩).symm⟩
      · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
        · exact ⟨x.1, hcomp₁ x⟩
        · exact ⟨x.1, hcomp₂ x⟩
    simp only [numComps]
    rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hlift₁_inj,
        Finset.card_image_of_injective _ hlift₂_inj]
  refine ⟨hV, hE, hF, hC, fun hG => ?_⟩
  have h1 := M₁.isGenusZero_le
  have h2 := M₂.isGenusZero_le
  unfold IsGenusZero eulerChar at hG h1 h2 ⊢
  constructor <;> omega

lemma numComps_eq_one_of_connected [Nonempty D] {M : DartMap D}
    (hconn : ∀ x y : D, M.MapReach x y) : M.numComps = 1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty D›
  have hsing : Finset.univ.image M.compSet = {M.compSet x₀} := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩; exact compSet_eq_iff.mpr (hconn x x₀)
    · rintro rfl; exact ⟨x₀, rfl⟩
  simp [numComps, hsing]

end EquivAndRestrict

/-! ### Discrete Jordan Curve Theorem via 4-Cycle Unzipping -/
section UnzipCycle

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A simple directed cycle of `L ≥ 3` darts in a combinatorial map `M`:
- `d i` goes from vertex `v_i` to `v_{i+1}` (so `M.α (d i)` shares a vertex with `d (i + 1)`),
- the `L` vertices `v_i = orbitSet M.σ (d i)` are pairwise distinct. -/
structure SimpleDartCycle (M : DartMap D) (L : ℕ) where
  hL : 3 ≤ L
  d : Fin L → D
  hconn : ∀ i : Fin L, M.σ.SameCycle (M.α (d i)) (d (i + ⟨1, by omega⟩))
  hdist : ∀ i j : Fin L, M.σ.SameCycle (d i) (d j) → i = j

namespace SimpleDartCycle

variable {M : DartMap D} {L : ℕ} (γ : SimpleDartCycle M L)

/-- Cyclic successor in `Fin L`. -/
def next (i : Fin L) : Fin L := i + ⟨1, by have := γ.hL; omega⟩

/-- Cyclic predecessor in `Fin L`. -/
def prev (i : Fin L) : Fin L := i - ⟨1, by have := γ.hL; omega⟩

lemma next_val (i : Fin L) : (γ.next i).1 = if i.1 + 1 < L then i.1 + 1 else 0 := by
  have hL := γ.hL; have hi := i.2
  simp only [next, Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.1 + 1 = L := by omega
    rw [this, Nat.mod_self]

lemma prev_val (i : Fin L) : (γ.prev i).1 = if i.1 = 0 then L - 1 else i.1 - 1 := by
  have hL := γ.hL; have hi := i.2
  simp only [prev, Fin.val_sub]
  split_ifs with h
  · rw [h, add_zero]; exact Nat.mod_eq_of_lt (by omega)
  · have : L - 1 + i.1 = L + (i.1 - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma prev_next (i : Fin L) : γ.prev (γ.next i) = i := by
  have hL := γ.hL; have hi := i.2
  ext; rw [γ.prev_val, γ.next_val]
  by_cases h : i.1 + 1 < L
  · simp [h]
  · have : i.1 = L - 1 := by omega
    simp [h]; omega

lemma next_prev (i : Fin L) : γ.next (γ.prev i) = i := by
  have hL := γ.hL; have hi := i.2
  ext; rw [γ.next_val, γ.prev_val]
  by_cases h : i.1 = 0
  · simp [h]; omega
  · have hlt : i.1 - 1 + 1 < L := by omega
    simp [h, hlt]; omega

lemma next_ne_self (i : Fin L) : γ.next i ≠ i := by
  intro h
  have hL := γ.hL; have hi := i.2
  have hval := congrArg Fin.val h
  rw [γ.next_val] at hval
  split_ifs at hval <;> omega

lemma next_ne_prev (i : Fin L) : γ.next i ≠ γ.prev i := by
  intro h
  have hL := γ.hL; have hi := i.2
  have hval := congrArg Fin.val h
  rw [γ.next_val, γ.prev_val] at hval
  split_ifs at hval <;> omega

/-- Incoming reversed cycle dart at vertex `v_i`: `a i := M.α (d (i - 1))`. -/
def a (i : Fin L) : D := M.α (γ.d (γ.prev i))

lemma a_next (i : Fin L) : γ.a (γ.next i) = M.α (γ.d i) := by
  simp [a, γ.prev_next]

lemma α_a (i : Fin L) : M.α (γ.a i) = γ.d (γ.prev i) := by
  simp [a, M.α_inv]

lemma sameCycle_a_d (i : Fin L) : M.σ.SameCycle (γ.a i) (γ.d i) := by
  have := γ.hconn (γ.prev i)
  rwa [show γ.prev i + ⟨1, by have := γ.hL; omega⟩ = i from γ.next_prev i] at this

lemma d_inj : Function.Injective γ.d := fun i j h => γ.hdist i j (h ▸ Perm.SameCycle.rfl)

lemma a_inj : Function.Injective γ.a := fun i j h => by
  have := γ.d_inj (M.α.injective h)
  have := congrArg γ.next this
  simpa [γ.next_prev] using this

lemma d_ne_a (i j : Fin L) : γ.d i ≠ γ.a j := by
  intro h
  have h1 : M.σ.SameCycle (γ.d i) (γ.d j) := by rw [h]; exact γ.sameCycle_a_d j
  have hij : i = j := γ.hdist i j h1
  subst hij
  have h2 : M.α (γ.d i) = γ.d (γ.prev i) := by rw [h, γ.α_a]
  have h3 : M.σ.SameCycle (γ.d (γ.prev i)) (γ.d (γ.next i)) := by
    rw [← h2]; exact γ.hconn i
  exact γ.next_ne_prev i (γ.hdist _ _ h3).symm

/-- Ambient dart type for the unzipped map along `γ`: old darts `D`, left boundary `l_i`,
and right boundary `r_i`. -/
abbrev UnzipDart (D : Type*) (L : ℕ) := D ⊕ (Fin L ⊕ Fin L)

def uOld (x : D) : UnzipDart D L := Sum.inl x
def uLeft (i : Fin L) : UnzipDart D L := Sum.inr (Sum.inl i)
def uRight (i : Fin L) : UnzipDart D L := Sum.inr (Sum.inr i)

/-- Single-vertex 4-cycle `(a_i, l_{i-1}, d_i, r_i)` on `UnzipDart D L`. -/
def vertexFourCycle (i : Fin L) : Perm (UnzipDart D L) :=
  swap (uOld (γ.a i)) (uLeft (γ.prev i)) *
  swap (uLeft (γ.prev i)) (uOld (γ.d i)) *
  swap (uOld (γ.d i)) (uRight i)

lemma vertexFourCycle_a (i : Fin L) :
    γ.vertexFourCycle i (uOld (γ.a i)) = uLeft (γ.prev i) := by
  have h1 : (uOld (γ.a i) : UnzipDart D L) ≠ uOld (γ.d i) := fun h =>
    γ.d_ne_a i i (Sum.inl.inj h).symm
  dsimp only [vertexFourCycle]
  rw [Perm.mul_apply, Perm.mul_apply,
      swap_apply_of_ne_of_ne h1 (by simp [uOld, uRight]),
      swap_apply_of_ne_of_ne (by simp [uOld, uLeft]) h1,
      swap_apply_left]

lemma vertexFourCycle_l (i : Fin L) :
    γ.vertexFourCycle i (uLeft (γ.prev i)) = uOld (γ.d i) := by
  have h1 : (uLeft (γ.prev i) : UnzipDart D L) ≠ uOld (γ.d i) := by simp [uLeft, uOld]
  have h2 : (uLeft (γ.prev i) : UnzipDart D L) ≠ uRight i := by simp [uLeft, uRight]
  have h3 : (uOld (γ.d i) : UnzipDart D L) ≠ uOld (γ.a i) := fun h => γ.d_ne_a i i (Sum.inl.inj h)
  dsimp only [vertexFourCycle]
  rw [Perm.mul_apply, Perm.mul_apply,
      swap_apply_of_ne_of_ne h1 h2, swap_apply_left,
      swap_apply_of_ne_of_ne h3 h1.symm]

lemma vertexFourCycle_d (i : Fin L) :
    γ.vertexFourCycle i (uOld (γ.d i)) = uRight i := by
  have h1 : (uRight i : UnzipDart D L) ≠ uLeft (γ.prev i) := by simp [uRight, uLeft]
  have h2 : (uRight i : UnzipDart D L) ≠ uOld (γ.d i) := by simp [uRight, uOld]
  have h3 : (uRight i : UnzipDart D L) ≠ uOld (γ.a i) := by simp [uRight, uOld]
  dsimp only [vertexFourCycle]
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left,
      swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h3 h1]

lemma vertexFourCycle_r (i : Fin L) :
    γ.vertexFourCycle i (uRight i) = uOld (γ.a i) := by
  dsimp only [vertexFourCycle]
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right, swap_apply_right, swap_apply_right]

lemma vertexFourCycle_other (i : Fin L) {z : UnzipDart D L}
    (h1 : z ≠ uOld (γ.a i)) (h2 : z ≠ uLeft (γ.prev i))
    (h3 : z ≠ uOld (γ.d i)) (h4 : z ≠ uRight i) :
    γ.vertexFourCycle i z = z := by
  dsimp only [vertexFourCycle]
  rw [Perm.mul_apply, Perm.mul_apply,
      swap_apply_of_ne_of_ne h3 h4,
      swap_apply_of_ne_of_ne h2 h3,
      swap_apply_of_ne_of_ne h1 h2]

/-- The support `{a_i, l_{i-1}, d_i, r_i}` of `vertexFourCycle i` is pairwise disjoint for `i ≠ j`. -/
lemma vertexFourCycle_disjoint_support {i j : Fin L} (hij : i ≠ j) :
    (uOld (γ.a i) : UnzipDart D L) ≠ uOld (γ.a j) ∧
    (uOld (γ.a i) : UnzipDart D L) ≠ uLeft (γ.prev j) ∧
    (uOld (γ.a i) : UnzipDart D L) ≠ uOld (γ.d j) ∧
    (uOld (γ.a i) : UnzipDart D L) ≠ uRight j ∧
    (uLeft (γ.prev i) : UnzipDart D L) ≠ uOld (γ.a j) ∧
    (uLeft (γ.prev i) : UnzipDart D L) ≠ uLeft (γ.prev j) ∧
    (uLeft (γ.prev i) : UnzipDart D L) ≠ uOld (γ.d j) ∧
    (uLeft (γ.prev i) : UnzipDart D L) ≠ uRight j ∧
    (uOld (γ.d i) : UnzipDart D L) ≠ uOld (γ.a j) ∧
    (uOld (γ.d i) : UnzipDart D L) ≠ uLeft (γ.prev j) ∧
    (uOld (γ.d i) : UnzipDart D L) ≠ uOld (γ.d j) ∧
    (uOld (γ.d i) : UnzipDart D L) ≠ uRight j ∧
    (uRight i : UnzipDart D L) ≠ uOld (γ.a j) ∧
    (uRight i : UnzipDart D L) ≠ uLeft (γ.prev j) ∧
    (uRight i : UnzipDart D L) ≠ uOld (γ.d j) ∧
    (uRight i : UnzipDart D L) ≠ uRight j := by
  have hprev_ne : γ.prev i ≠ γ.prev j := fun h => hij (by simpa [γ.next_prev] using congrArg γ.next h)
  refine ⟨fun h => hij (γ.a_inj (Sum.inl.inj h)), by simp [uOld, uLeft],
    fun h => γ.d_ne_a j i (Sum.inl.inj h).symm, by simp [uOld, uRight],
    by simp [uLeft, uOld], fun h => hprev_ne (Sum.inl.inj (Sum.inr.inj h)),
    by simp [uLeft, uOld], by simp [uLeft, uRight],
    fun h => γ.d_ne_a i j (Sum.inl.inj h), by simp [uOld, uLeft],
    fun h => hij (γ.d_inj (Sum.inl.inj h)), by simp [uOld, uRight],
    by simp [uRight, uOld], by simp [uRight, uLeft],
    by simp [uRight, uOld], fun h => hij (Sum.inr.inj (Sum.inr.inj h))⟩

/-- Prefix product `ρ_k = vertexFourCycle (k-1) * ... * vertexFourCycle 0` for `k ≤ L`. -/
def rhoPrefix (γ : SimpleDartCycle M L) : ∀ k : ℕ, k ≤ L → Perm (UnzipDart D L)
  | 0, _ => 1
  | k + 1, hk => γ.vertexFourCycle ⟨k, by omega⟩ * rhoPrefix γ k (by omega)

/-- Full re-routing permutation `ρ = rhoPrefix L`. -/
def rho : Perm (UnzipDart D L) := γ.rhoPrefix L le_rfl

lemma rhoPrefix_apply_lt : ∀ (k : ℕ) (hk : k ≤ L) (i : Fin L), i.1 < k →
    γ.rhoPrefix k hk (uOld (γ.a i)) = uLeft (γ.prev i) ∧
    γ.rhoPrefix k hk (uLeft (γ.prev i)) = uOld (γ.d i) ∧
    γ.rhoPrefix k hk (uOld (γ.d i)) = uRight i ∧
    γ.rhoPrefix k hk (uRight i) = uOld (γ.a i) := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro hk i hi
    simp only [rhoPrefix, Perm.mul_apply]
    by_cases him : i.1 = m
    · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext him
      rw [hi_eq]
      have hfix : ∀ (n : ℕ) (hn : n ≤ L) (z : UnzipDart D L),
          (∀ j : Fin L, j.1 < n → z ≠ uOld (γ.a j) ∧ z ≠ uLeft (γ.prev j) ∧
            z ≠ uOld (γ.d j) ∧ z ≠ uRight j) → γ.rhoPrefix n hn z = z := by
        intro n
        induction n with
        | zero => intro _ _ _; rfl
        | succ r ihr =>
          intro hnr z hz
          simp only [rhoPrefix, Perm.mul_apply]
          rw [ihr (by omega) z (fun j hj => hz j (by omega))]
          have hzr := hz ⟨r, by omega⟩ (Nat.lt_succ_self r)
          exact γ.vertexFourCycle_other ⟨r, by omega⟩ hzr.1 hzr.2.1 hzr.2.2.1 hzr.2.2.2
      have hd_all : ∀ j : Fin L, j.1 < m → (⟨m, by omega⟩ : Fin L) ≠ j := fun j hj heq => by
        have := congrArg Fin.val heq; omega
      have hfa : γ.rhoPrefix m (by omega) (uOld (γ.a ⟨m, by omega⟩)) = uOld (γ.a ⟨m, by omega⟩) :=
        hfix m (by omega) _ (fun j hj => let h := γ.vertexFourCycle_disjoint_support (hd_all j hj); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      have hfl : γ.rhoPrefix m (by omega) (uLeft (γ.prev ⟨m, by omega⟩)) = uLeft (γ.prev ⟨m, by omega⟩) :=
        hfix m (by omega) _ (fun j hj => let h := γ.vertexFourCycle_disjoint_support (hd_all j hj); ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩)
      have hfd : γ.rhoPrefix m (by omega) (uOld (γ.d ⟨m, by omega⟩)) = uOld (γ.d ⟨m, by omega⟩) :=
        hfix m (by omega) _ (fun j hj => let h := γ.vertexFourCycle_disjoint_support (hd_all j hj); ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      have hfr : γ.rhoPrefix m (by omega) (uRight ⟨m, by omega⟩) = uRight ⟨m, by omega⟩ :=
        hfix m (by omega) _ (fun j hj => let h := γ.vertexFourCycle_disjoint_support (hd_all j hj); ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      rw [hfa, hfl, hfd, hfr]
      exact ⟨γ.vertexFourCycle_a _, γ.vertexFourCycle_l _, γ.vertexFourCycle_d _, γ.vertexFourCycle_r _⟩
    · have him' : i.1 < m := by omega
      have hne : i ≠ ⟨m, by omega⟩ := fun h => him (congrArg Fin.val h)
      have hrec := ih (by omega) i him'
      have hdis := γ.vertexFourCycle_disjoint_support hne
      rw [hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2]
      exact ⟨γ.vertexFourCycle_other _ hdis.2.2.2.2.1 hdis.2.2.2.2.2.1 hdis.2.2.2.2.2.2.1 hdis.2.2.2.2.2.2.2.1,
             γ.vertexFourCycle_other _ hdis.2.2.2.2.2.2.2.2.1 hdis.2.2.2.2.2.2.2.2.2.1 hdis.2.2.2.2.2.2.2.2.2.2.1 hdis.2.2.2.2.2.2.2.2.2.2.2.1,
             γ.vertexFourCycle_other _ hdis.2.2.2.2.2.2.2.2.2.2.2.2.1 hdis.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdis.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdis.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
             γ.vertexFourCycle_other _ hdis.1 hdis.2.1 hdis.2.2.1 hdis.2.2.2.1⟩

lemma rho_a (i : Fin L) : γ.rho (uOld (γ.a i)) = uLeft (γ.prev i) :=
  (γ.rhoPrefix_apply_lt L le_rfl i i.2).1

lemma rho_l (i : Fin L) : γ.rho (uLeft (γ.prev i)) = uOld (γ.d i) :=
  (γ.rhoPrefix_apply_lt L le_rfl i i.2).2.1

lemma rho_d (i : Fin L) : γ.rho (uOld (γ.d i)) = uRight i :=
  (γ.rhoPrefix_apply_lt L le_rfl i i.2).2.2.1

lemma rho_r (i : Fin L) : γ.rho (uRight i) = uOld (γ.a i) :=
  (γ.rhoPrefix_apply_lt L le_rfl i i.2).2.2.2

lemma rho_other_old {x : D} (hd : ∀ i : Fin L, x ≠ γ.d i) (ha : ∀ i : Fin L, x ≠ γ.a i) :
    γ.rho (uOld x) = uOld x := by
  suffices ∀ (k : ℕ) (hk : k ≤ L), γ.rhoPrefix k hk (uOld x) = uOld x from this L le_rfl
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hk
    simp only [rhoPrefix, Perm.mul_apply, ih (by omega)]
    exact γ.vertexFourCycle_other ⟨m, by omega⟩
      (fun h => ha _ (Sum.inl.inj h)) (by simp [uOld, uLeft])
      (fun h => hd _ (Sum.inl.inj h)) (by simp [uOld, uRight])

/-- Helper function for `unzipAlpha`. -/
noncomputable def unzipAlphaFun (z : UnzipDart D L) : UnzipDart D L :=
  match z with
  | Sum.inl x =>
    if h1 : ∃ i : Fin L, x = γ.d i then uLeft h1.choose
    else if h2 : ∃ i : Fin L, x = M.α (γ.d i) then uRight h2.choose
    else uOld (M.α x)
  | Sum.inr (Sum.inl i) => uOld (γ.d i)
  | Sum.inr (Sum.inr i) => uOld (M.α (γ.d i))

lemma unzipAlphaFun_d (i : Fin L) : γ.unzipAlphaFun (uOld (γ.d i)) = uLeft i := by
  dsimp only [unzipAlphaFun, uOld]
  have h1 : ∃ j : Fin L, γ.d i = γ.d j := ⟨i, rfl⟩
  simp only [h1, ↓reduceDIte]
  exact congrArg uLeft (γ.d_inj h1.choose_spec).symm

lemma unzipAlphaFun_l (i : Fin L) : γ.unzipAlphaFun (uLeft i) = uOld (γ.d i) := rfl

lemma unzipAlphaFun_αd (i : Fin L) : γ.unzipAlphaFun (uOld (M.α (γ.d i))) = uRight i := by
  dsimp only [unzipAlphaFun, uOld]
  have h1 : ¬ ∃ j : Fin L, M.α (γ.d i) = γ.d j := by
    rintro ⟨j, hj⟩
    exact γ.d_ne_a j (γ.next i) (hj.symm.trans (γ.a_next i).symm)
  have h2 : ∃ j : Fin L, M.α (γ.d i) = M.α (γ.d j) := ⟨i, rfl⟩
  simp only [h1, h2, ↓reduceDIte]
  exact congrArg uRight (γ.d_inj (M.α.injective h2.choose_spec)).symm

lemma unzipAlphaFun_r (i : Fin L) : γ.unzipAlphaFun (uRight i) = uOld (M.α (γ.d i)) := rfl

lemma unzipAlphaFun_other {x : D} (hd : ∀ i : Fin L, x ≠ γ.d i) (ha : ∀ i : Fin L, x ≠ γ.a i) :
    γ.unzipAlphaFun (uOld x) = uOld (M.α x) := by
  dsimp only [unzipAlphaFun, uOld]
  have h1 : ¬ ∃ j : Fin L, x = γ.d j := fun ⟨j, hj⟩ => hd j hj
  have h2 : ¬ ∃ j : Fin L, x = M.α (γ.d j) := fun ⟨j, hj⟩ =>
    ha (γ.next j) (hj.trans (γ.a_next j).symm)
  simp only [h1, h2, ↓reduceDIte]

/-- Re-paired edge involution `α'` on `UnzipDart D L`:
pairs `d_i ↔ l_i`, `M.α (d_i) ↔ r_i`, and preserves `M.α` on all non-cycle darts. -/
noncomputable def unzipAlpha : Perm (UnzipDart D L) :=
  Function.Involutive.toPerm γ.unzipAlphaFun (fun z => by
    rcases z with x | (i | i)
    · by_cases h1 : ∃ j : Fin L, x = γ.d j
      · rcases h1 with ⟨j, rfl⟩
        change γ.unzipAlphaFun (γ.unzipAlphaFun (uOld (γ.d j))) = uOld (γ.d j)
        rw [γ.unzipAlphaFun_d, γ.unzipAlphaFun_l]
      · by_cases h2 : ∃ j : Fin L, x = M.α (γ.d j)
        · rcases h2 with ⟨j, rfl⟩
          change γ.unzipAlphaFun (γ.unzipAlphaFun (uOld (M.α (γ.d j)))) = uOld (M.α (γ.d j))
          rw [γ.unzipAlphaFun_αd, γ.unzipAlphaFun_r]
        · have hd : ∀ j, x ≠ γ.d j := fun j hj => h1 ⟨j, hj⟩
          have ha : ∀ j, x ≠ γ.a j := fun j hj => h2 ⟨γ.prev j, hj⟩
          have hd' : ∀ j, M.α x ≠ γ.d j := fun j hj =>
            h2 ⟨j, M.α.injective (by simpa [M.α_inv] using hj)⟩
          have ha' : ∀ j, M.α x ≠ γ.a j := fun j hj =>
            h1 ⟨γ.prev j, M.α.injective (by simpa [a, M.α_inv] using hj)⟩
          change γ.unzipAlphaFun (γ.unzipAlphaFun (uOld x)) = uOld x
          rw [γ.unzipAlphaFun_other hd ha, γ.unzipAlphaFun_other hd' ha', M.α_inv]
    · exact γ.unzipAlphaFun_d i
    · exact γ.unzipAlphaFun_αd i)

lemma unzipAlpha_d (i : Fin L) : γ.unzipAlpha (uOld (γ.d i)) = uLeft i := γ.unzipAlphaFun_d i
lemma unzipAlpha_l (i : Fin L) : γ.unzipAlpha (uLeft i) = uOld (γ.d i) := γ.unzipAlphaFun_l i
lemma unzipAlpha_αd (i : Fin L) : γ.unzipAlpha (uOld (M.α (γ.d i))) = uRight i := γ.unzipAlphaFun_αd i
lemma unzipAlpha_r (i : Fin L) : γ.unzipAlpha (uRight i) = uOld (M.α (γ.d i)) := γ.unzipAlphaFun_r i
lemma unzipAlpha_other {x : D} (hd : ∀ i : Fin L, x ≠ γ.d i) (ha : ∀ i : Fin L, x ≠ γ.a i) :
    γ.unzipAlpha (uOld x) = uOld (M.α x) := γ.unzipAlphaFun_other hd ha

/-- The unzipped combinatorial map `M_unzip` on `D ⊕ Fin L ⊕ Fin L` obtained by cutting `M` along `γ`. -/
noncomputable def unzipMap : DartMap (UnzipDart D L) where
  α := γ.unzipAlpha
  σ := γ.rho * Equiv.Perm.sumCongr M.σ 1
  α_inv z := by
    rcases z with x | (i | i)
    · by_cases h1 : ∃ j : Fin L, x = γ.d j
      · rcases h1 with ⟨j, rfl⟩
        change γ.unzipAlpha (γ.unzipAlpha (uOld (γ.d j))) = uOld (γ.d j)
        rw [γ.unzipAlpha_d, γ.unzipAlpha_l]
      · by_cases h2 : ∃ j : Fin L, x = M.α (γ.d j)
        · rcases h2 with ⟨j, rfl⟩
          change γ.unzipAlpha (γ.unzipAlpha (uOld (M.α (γ.d j)))) = uOld (M.α (γ.d j))
          rw [γ.unzipAlpha_αd, γ.unzipAlpha_r]
        · have hd : ∀ j, x ≠ γ.d j := fun j hj => h1 ⟨j, hj⟩
          have ha : ∀ j, x ≠ γ.a j := fun j hj => h2 ⟨γ.prev j, hj⟩
          have hd' : ∀ j, M.α x ≠ γ.d j := fun j hj =>
            h2 ⟨j, M.α.injective (by simpa [M.α_inv] using hj)⟩
          have ha' : ∀ j, M.α x ≠ γ.a j := fun j hj =>
            h1 ⟨γ.prev j, M.α.injective (by simpa [a, M.α_inv] using hj)⟩
          change γ.unzipAlpha (γ.unzipAlpha (uOld x)) = uOld x
          rw [γ.unzipAlpha_other hd ha, γ.unzipAlpha_other hd' ha', M.α_inv]
    · exact γ.unzipAlpha_d i
    · exact γ.unzipAlpha_αd i
  α_no_fix z h := by
    rcases z with x | (i | i)
    · by_cases h1 : ∃ j : Fin L, x = γ.d j
      · rcases h1 with ⟨j, rfl⟩
        change γ.unzipAlpha (uOld (γ.d j)) = uOld (γ.d j) at h
        rw [γ.unzipAlpha_d] at h; cases h
      · by_cases h2 : ∃ j : Fin L, x = M.α (γ.d j)
        · rcases h2 with ⟨j, rfl⟩
          change γ.unzipAlpha (uOld (M.α (γ.d j))) = uOld (M.α (γ.d j)) at h
          rw [γ.unzipAlpha_αd] at h; cases h
        · have hd : ∀ j, x ≠ γ.d j := fun j hj => h1 ⟨j, hj⟩
          have ha : ∀ j, x ≠ γ.a j := fun j hj => h2 ⟨γ.prev j, hj⟩
          change γ.unzipAlpha (uOld x) = uOld x at h
          rw [γ.unzipAlpha_other hd ha] at h
          exact M.α_no_fix x (Sum.inl.inj h)
    · change γ.unzipAlpha (uLeft i) = uLeft i at h
      rw [γ.unzipAlpha_l] at h; cases h
    · change γ.unzipAlpha (uRight i) = uRight i at h
      rw [γ.unzipAlpha_r] at h; cases h

/-- Pointwise face identity on old darts: `φ'(uOld x) = uOld (M.φ x)` for EVERY `x : D`! -/
lemma unzipMap_φ_old (x : D) : γ.unzipMap.φ (uOld x) = uOld (M.φ x) := by
  apply γ.unzipMap.σ.injective
  have h1 : γ.unzipMap.σ (γ.unzipMap.φ (uOld x)) = γ.unzipMap.α (uOld x) := by
    simp [DartMap.φ]
  rw [h1]
  change γ.unzipAlpha (uOld x) =
    (γ.rho * (Equiv.Perm.sumCongr M.σ 1 : Perm (UnzipDart D L))) (uOld (M.φ x))
  have hσ_φ : (Equiv.Perm.sumCongr M.σ 1 : Perm (UnzipDart D L)) (uOld (M.φ x)) = uOld (M.α x) := by
    simp [uOld, DartMap.φ]
  rw [Perm.mul_apply, hσ_φ]
  by_cases h1 : ∃ i : Fin L, x = γ.d i
  · rcases h1 with ⟨i, rfl⟩
    rw [γ.unzipAlpha_d i, ← γ.a_next i, γ.rho_a (γ.next i), γ.prev_next]
  · by_cases h2 : ∃ i : Fin L, x = M.α (γ.d i)
    · rcases h2 with ⟨i, rfl⟩
      rw [γ.unzipAlpha_αd i, M.α_inv, γ.rho_d i]
    · have hd : ∀ i, x ≠ γ.d i := fun i hi => h1 ⟨i, hi⟩
      have ha : ∀ i, x ≠ γ.a i := fun i hi => h2 ⟨γ.prev i, hi⟩
      have hd' : ∀ i, M.α x ≠ γ.d i := fun i hi =>
        h2 ⟨i, M.α.injective (by simpa [M.α_inv] using hi)⟩
      have ha' : ∀ i, M.α x ≠ γ.a i := fun i hi =>
        h1 ⟨γ.prev i, M.α.injective (by simpa [a, M.α_inv] using hi)⟩
      rw [γ.unzipAlpha_other hd ha, γ.rho_other_old hd' ha']

/-- New outer boundary face of `M_int`: `φ'(uLeft i) = uLeft (i - 1)`. -/
lemma unzipMap_φ_left (i : Fin L) : γ.unzipMap.φ (uLeft i) = uLeft (γ.prev i) := by
  apply γ.unzipMap.σ.injective
  have h1 : γ.unzipMap.σ (γ.unzipMap.φ (uLeft i)) = γ.unzipMap.α (uLeft i) := by simp [DartMap.φ]
  rw [h1]
  change γ.unzipAlpha (uLeft i) =
    (γ.rho * (Equiv.Perm.sumCongr M.σ 1 : Perm (UnzipDart D L))) (uLeft (γ.prev i))
  rw [γ.unzipAlpha_l, Perm.mul_apply]
  exact (γ.rho_l i).symm

/-- New inner boundary face of `M_ext`: `φ'(uRight i) = uRight (i + 1)`. -/
lemma unzipMap_φ_right (i : Fin L) : γ.unzipMap.φ (uRight i) = uRight (γ.next i) := by
  apply γ.unzipMap.σ.injective
  have h1 : γ.unzipMap.σ (γ.unzipMap.φ (uRight i)) = γ.unzipMap.α (uRight i) := by simp [DartMap.φ]
  rw [h1]
  change γ.unzipAlpha (uRight i) =
    (γ.rho * (Equiv.Perm.sumCongr M.σ 1 : Perm (UnzipDart D L))) (uRight (γ.next i))
  rw [γ.unzipAlpha_r, Perm.mul_apply, ← γ.a_next i]
  exact (γ.rho_r (γ.next i)).symm

/-- Exact vertex, edge, and face counts of `γ.unzipMap`: `|V'| = |V| + L`, `|E'| = |E| + L`,
`|F'| = |F| + 2`. -/
theorem unzipMap_counts :
    γ.unzipMap.numVerts = M.numVerts + L ∧
    γ.unzipMap.numEdges = M.numEdges + L ∧
    γ.unzipMap.numFaces = M.numFaces + 2 := by
  have hL := γ.hL
  have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  have hE : γ.unzipMap.numEdges = M.numEdges + L := by
    have h1 := two_mul_numOrbits_involution M.α_inv M.α_no_fix
    have h2 := two_mul_numOrbits_involution γ.unzipMap.α_inv γ.unzipMap.α_no_fix
    have hcard : Fintype.card (UnzipDart D L) = Fintype.card D + 2 * L := by
      simp [UnzipDart]; omega
    dsimp only [numEdges]
    omega
  have hF : γ.unzipMap.numFaces = M.numFaces + 2 := by
    let π_l : Perm (Fin L) :=
      { toFun := γ.prev, invFun := γ.next, left_inv := γ.next_prev, right_inv := γ.prev_next }
    let π_r : Perm (Fin L) :=
      { toFun := γ.next, invFun := γ.prev, left_inv := γ.prev_next, right_inv := γ.next_prev }
    have hφ_eq : γ.unzipMap.φ = Equiv.Perm.sumCongr M.φ (Equiv.Perm.sumCongr π_l π_r) := by
      ext z
      rcases z with x | (i | i)
      · exact γ.unzipMap_φ_old x
      · exact γ.unzipMap_φ_left i
      · exact γ.unzipMap_φ_right i
    have hpow_r : ∀ (n : ℕ), (π_r ^ n) ⟨0, by omega⟩ = ⟨n % L, Nat.mod_lt n (by omega)⟩ := by
      intro n
      induction n with
      | zero => ext; simp
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply, ih]
        ext; change (γ.next ⟨m % L, Nat.mod_lt m (by omega)⟩).1 = (m + 1) % L
        rw [γ.next_val]
        simp only []
        have hm := Nat.mod_lt m (show 0 < L by omega)
        rw [Nat.add_mod m 1 L, Nat.mod_eq_of_lt (show 1 < L by omega)]
        split_ifs with h
        · exact (Nat.mod_eq_of_lt h).symm
        · have : m % L + 1 = L := by omega
          rw [this, Nat.mod_self]
    have htrans_r : ∀ i j : Fin L, π_r.SameCycle i j := by
      have h0 : ∀ k : Fin L, π_r.SameCycle ⟨0, by omega⟩ k := fun k =>
        ⟨(k.1 : ℤ), by rw [zpow_natCast, hpow_r]; ext; exact Nat.mod_eq_of_lt k.2⟩
      intro i j; exact (h0 i).symm.trans (h0 j)
    have htrans_l : ∀ i j : Fin L, π_l.SameCycle i j := by
      intro i j
      have hinv : π_l = π_r⁻¹ := by ext x; rfl
      rw [hinv, Perm.sameCycle_inv]
      exact htrans_r i j
    have h1 : numOrbits π_l = 1 := numOrbits_eq_one_of_transitive htrans_l
    have h2 : numOrbits π_r = 1 := numOrbits_eq_one_of_transitive htrans_r
    simp only [numFaces, hφ_eq, numOrbits_sumCongr, h1, h2]
  have hV : γ.unzipMap.numVerts = M.numVerts + L := by
    let σ_lift : Perm (UnzipDart D L) := Equiv.Perm.sumCongr M.σ 1
    have hσ_lift_orbits : numOrbits σ_lift = M.numVerts + 2 * L := by
      have h1 : numOrbits (1 : Perm (Fin L)) = L := by
        classical
        have horb : ∀ i : Fin L, orbitSet (1 : Perm (Fin L)) i = {i} := fun i => by
          ext j; simp [mem_orbitSet, Perm.SameCycle, eq_comm]
        have hinj : Function.Injective (orbitSet (1 : Perm (Fin L))) := fun i j h => by
          rw [horb, horb] at h; exact Finset.singleton_injective h
        simp [numOrbits, Finset.card_image_of_injective _ hinj]
      have h2 : numOrbits (1 : Perm (Fin L ⊕ Fin L)) = 2 * L := by
        have : (1 : Perm (Fin L ⊕ Fin L)) = Equiv.Perm.sumCongr (1 : Perm (Fin L)) (1 : Perm (Fin L)) := by
          ext (i | i) <;> rfl
        rw [this, numOrbits_sumCongr, h1]; omega
      simp [numVerts, σ_lift, numOrbits_sumCongr, h2]
    suffices ∀ (k : ℕ) (hk : k ≤ L),
        numOrbits (γ.rhoPrefix k hk * σ_lift) + k = numOrbits σ_lift by
      have h := this L le_rfl
      change numOrbits (γ.rho * σ_lift) = M.numVerts + L
      dsimp only [rho]
      omega
    intro k
    induction k with
    | zero => intro _; simp [rhoPrefix]
    | succ m ih =>
      intro hk
      let π := γ.rhoPrefix m (by omega) * σ_lift
      let idx : Fin L := ⟨m, by omega⟩
      have heq : γ.rhoPrefix (m + 1) hk * σ_lift = γ.vertexFourCycle idx * π := by
        simp only [rhoPrefix, π, idx, mul_assoc]
      rw [heq]
      have hfix_ge : ∀ (n : ℕ) (hn : n ≤ m) (z : UnzipDart D L),
          (∀ j : Fin L, j.1 < n → z ≠ uOld (γ.a j) ∧ z ≠ uLeft (γ.prev j) ∧
            z ≠ uOld (γ.d j) ∧ z ≠ uRight j) → γ.rhoPrefix n (by omega) z = z := by
        intro n
        induction n with
        | zero => intro _ _ _; rfl
        | succ r ihr =>
          intro hnr z hz
          simp only [rhoPrefix, Perm.mul_apply]
          rw [ihr (by omega) z (fun j hj => hz j (by omega))]
          have hzr := hz ⟨r, by omega⟩ (Nat.lt_succ_self r)
          exact γ.vertexFourCycle_other ⟨r, by omega⟩ hzr.1 hzr.2.1 hzr.2.2.1 hzr.2.2.2
      have hne_idx : ∀ j : Fin L, j.1 < m → idx ≠ j := fun j hj h => by
        have := congrArg Fin.val h; dsimp [idx] at this; omega
      have hπ_l : π (uLeft (γ.prev idx)) = uLeft (γ.prev idx) := by
        dsimp only [π]; rw [Perm.mul_apply]
        change γ.rhoPrefix m (by omega) (uLeft (γ.prev idx)) = uLeft (γ.prev idx)
        exact hfix_ge m le_rfl _ (fun j hj =>
          let h := γ.vertexFourCycle_disjoint_support (hne_idx j hj)
          ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩)
      have hπ_r : π (uRight idx) = uRight idx := by
        dsimp only [π]; rw [Perm.mul_apply]
        change γ.rhoPrefix m (by omega) (uRight idx) = uRight idx
        exact hfix_ge m le_rfl _ (fun j hj =>
          let h := γ.vertexFourCycle_disjoint_support (hne_idx j hj)
          ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      have hπ_on_orb : ∀ x : D, M.σ.SameCycle x (γ.d idx) → π (uOld x) = uOld (M.σ x) := by
        intro x hxs
        dsimp only [π]; rw [Perm.mul_apply]
        change γ.rhoPrefix m (by omega) (uOld (M.σ x)) = uOld (M.σ x)
        have hσx_same : M.σ.SameCycle (M.σ x) (γ.d idx) :=
          (Perm.SameCycle.symm ⟨1, rfl⟩).trans hxs
        exact hfix_ge m le_rfl _ (fun j hj => by
          refine ⟨fun h => ?_, by simp [uOld, uLeft], fun h => ?_, by simp [uOld, uRight]⟩
          · have heq' : M.σ x = γ.a j := Sum.inl.inj h
            have hsame_ij : M.σ.SameCycle (γ.d j) (γ.d idx) :=
              (γ.sameCycle_a_d j).symm.trans (heq' ▸ hσx_same)
            exact hne_idx j hj (γ.hdist j idx hsame_ij).symm
          · have heq' : M.σ x = γ.d j := Sum.inl.inj h
            have hsame_ij : M.σ.SameCycle (γ.d j) (γ.d idx) := heq' ▸ hσx_same
            exact hne_idx j hj (γ.hdist j idx hsame_ij).symm)
      have hsame_ad : π.SameCycle (uOld (γ.a idx)) (uOld (γ.d idx)) := by
        obtain ⟨n, hn⟩ := (γ.sameCycle_a_d idx).exists_nat_pow_eq
        refine ⟨(n : ℤ), ?_⟩
        rw [zpow_natCast]
        have hpow : ∀ t : ℕ, ∀ x : D, M.σ.SameCycle x (γ.d idx) →
            (π ^ t) (uOld x) = uOld ((M.σ ^ t) x) := by
          intro t
          induction t with
          | zero => intro _ _; simp
          | succ r ihr =>
            intro x hx
            rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihr x hx]
            have hxr : M.σ.SameCycle ((M.σ ^ r) x) (γ.d idx) :=
              (Perm.SameCycle.symm ⟨(r : ℤ), by rw [zpow_natCast]⟩).trans hx
            exact hπ_on_orb _ hxr
        rw [hpow n (γ.a idx) (γ.sameCycle_a_d idx), hn]
      have hfour := numOrbits_fourCycle_mul
        (π := π) (a := uOld (γ.a idx)) (d := uOld (γ.d idx))
        (l := uLeft (γ.prev idx)) (r := uRight idx)
        (fun h => γ.d_ne_a idx idx (Sum.inl.inj h).symm)
        (by simp [uOld, uLeft]) (by simp [uOld, uRight])
        (by simp [uOld, uLeft]) (by simp [uOld, uRight]) (by simp [uLeft, uRight])
        hπ_l hπ_r hsame_ad
      have hrec := ih (by omega)
      change numOrbits (γ.vertexFourCycle idx * π) + 1 = numOrbits π at hfour
      change numOrbits π + m = numOrbits σ_lift at hrec
      omega
  exact ⟨hV, hE, hF⟩

/-- All left boundary darts `uLeft i` and cycle darts `uOld (γ.d i)` lie in the SAME component of `unzipMap`. -/
lemma unzipMap_reach_left (i : Fin L) :
    γ.unzipMap.MapReach (uLeft ⟨0, by have := γ.hL; omega⟩) (uLeft i) ∧
    γ.unzipMap.MapReach (uLeft ⟨0, by have := γ.hL; omega⟩) (uOld (γ.d i)) := by
  have hL := γ.hL
  have hstep : ∀ j : Fin L, γ.unzipMap.MapReach (uLeft j) (uLeft (γ.next j)) := fun j => by
    have h1 : γ.unzipMap.MapReach (uLeft (γ.next j)) (uLeft j) := by
      have := γ.unzipMap.mapReach_φ (uLeft (γ.next j))
      rwa [γ.unzipMap_φ_left, γ.prev_next] at this
    exact γ.unzipMap.mapReach_symm h1
  have hwalk_nat : ∀ (n : ℕ) (hn : n < L),
      γ.unzipMap.MapReach (uLeft ⟨0, by omega⟩) (uLeft ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact γ.unzipMap.mapReach_refl _
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hnext_eq : γ.next ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
        ext; rw [γ.next_val]; simp [hm]
      exact γ.unzipMap.mapReach_trans hprev (hnext_eq ▸ hstep ⟨m, by omega⟩)
  have hwalk_i : γ.unzipMap.MapReach (uLeft ⟨0, by omega⟩) (uLeft i) := by
    simpa using hwalk_nat i.1 i.2
  refine ⟨hwalk_i, γ.unzipMap.mapReach_trans hwalk_i ?_⟩
  change γ.unzipMap.MapReach (uLeft i) (γ.unzipMap.α (uLeft i))
  exact γ.unzipMap.mapReach_α (uLeft i)

/-- All right boundary darts `uRight i` and reversed cycle darts `uOld (γ.a i)` lie in the SAME component. -/
lemma unzipMap_reach_right (i : Fin L) :
    γ.unzipMap.MapReach (uRight ⟨0, by have := γ.hL; omega⟩) (uRight i) ∧
    γ.unzipMap.MapReach (uRight ⟨0, by have := γ.hL; omega⟩) (uOld (γ.a i)) := by
  have hL := γ.hL
  have hstep : ∀ j : Fin L, γ.unzipMap.MapReach (uRight j) (uRight (γ.next j)) := fun j => by
    have := γ.unzipMap.mapReach_φ (uRight j)
    rwa [γ.unzipMap_φ_right] at this
  have hwalk_nat : ∀ (n : ℕ) (hn : n < L),
      γ.unzipMap.MapReach (uRight ⟨0, by omega⟩) (uRight ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact γ.unzipMap.mapReach_refl _
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hnext_eq : γ.next ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
        ext; rw [γ.next_val]; simp [hm]
      exact γ.unzipMap.mapReach_trans hprev (hnext_eq ▸ hstep ⟨m, by omega⟩)
  have hwalk_i : γ.unzipMap.MapReach (uRight ⟨0, by omega⟩) (uRight i) := by
    simpa using hwalk_nat i.1 i.2
  refine ⟨hwalk_i, γ.unzipMap.mapReach_trans hwalk_i ?_⟩
  have hσ : γ.unzipMap.σ (uRight i) = uOld (γ.a i) := by
    change γ.rho (uRight i) = uOld (γ.a i)
    exact γ.rho_r i
  rw [← hσ]
  exact γ.unzipMap.mapReach_σ (uRight i)

/-- Every dart of `γ.unzipMap` reaches either `uLeft 0` or `uRight 0` (when `M` is connected). -/
lemma unzipMap_every_dart_reaches_lr (hconn : ∀ x y : D, M.MapReach x y) (z : UnzipDart D L) :
    γ.unzipMap.MapReach (uLeft ⟨0, by have := γ.hL; omega⟩) z ∨
    γ.unzipMap.MapReach (uRight ⟨0, by have := γ.hL; omega⟩) z := by
  let l0 : UnzipDart D L := uLeft ⟨0, by have := γ.hL; omega⟩
  let r0 : UnzipDart D L := uRight ⟨0, by have := γ.hL; omega⟩
  rcases z with x | (i | i)
  · have hwalk : M.MapReach x (γ.d ⟨0, by have := γ.hL; omega⟩) := hconn x _
    suffices ∀ u v : D, M.MapReach u v →
        (γ.unzipMap.MapReach l0 (uOld v) ∨ γ.unzipMap.MapReach r0 (uOld v)) →
        (γ.unzipMap.MapReach l0 (uOld u) ∨ γ.unzipMap.MapReach r0 (uOld u)) by
      exact this x _ hwalk (Or.inl (γ.unzipMap_reach_left _).2)
    intro u v huv
    induction huv with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hc
      apply ih
      by_cases hb_d : ∃ i : Fin L, b = γ.d i
      · rcases hb_d with ⟨i, rfl⟩; exact Or.inl (γ.unzipMap_reach_left i).2
      · by_cases hb_a : ∃ i : Fin L, b = γ.a i
        · rcases hb_a with ⟨i, rfl⟩; exact Or.inr (γ.unzipMap_reach_right i).2
        · have hbd : ∀ i, b ≠ γ.d i := fun i hi => hb_d ⟨i, hi⟩
          have hba : ∀ i, b ≠ γ.a i := fun i hi => hb_a ⟨i, hi⟩
          rcases hbc with rfl | rfl
          · have hstep : γ.unzipMap.α (uOld b) = uOld (M.α b) := γ.unzipAlpha_other hbd hba
            have hreach : γ.unzipMap.MapReach (uOld b) (uOld (M.α b)) := by
              rw [← hstep]; exact γ.unzipMap.mapReach_α (uOld b)
            rcases hc with h | h
            · exact Or.inl (γ.unzipMap.mapReach_trans h (γ.unzipMap.mapReach_symm hreach))
            · exact Or.inr (γ.unzipMap.mapReach_trans h (γ.unzipMap.mapReach_symm hreach))
          · by_cases hc_d : ∃ i : Fin L, M.σ b = γ.d i
            · rcases hc_d with ⟨i, hi⟩
              have hstep : γ.unzipMap.σ (uOld b) = uRight i := by
                change γ.rho (uOld (M.σ b)) = uRight i; rw [hi, γ.rho_d i]
              have hr : γ.unzipMap.MapReach (uOld b) (uRight i) := by
                rw [← hstep]; exact γ.unzipMap.mapReach_σ (uOld b)
              exact Or.inr (γ.unzipMap.mapReach_trans (γ.unzipMap_reach_right i).1 (γ.unzipMap.mapReach_symm hr))
            · by_cases hc_a : ∃ i : Fin L, M.σ b = γ.a i
              · rcases hc_a with ⟨i, hi⟩
                have hstep : γ.unzipMap.σ (uOld b) = uLeft (γ.prev i) := by
                  change γ.rho (uOld (M.σ b)) = uLeft (γ.prev i); rw [hi, γ.rho_a i]
                have hl : γ.unzipMap.MapReach (uOld b) (uLeft (γ.prev i)) := by
                  rw [← hstep]; exact γ.unzipMap.mapReach_σ (uOld b)
                exact Or.inl (γ.unzipMap.mapReach_trans (γ.unzipMap_reach_left (γ.prev i)).1 (γ.unzipMap.mapReach_symm hl))
              · have hcd : ∀ i, M.σ b ≠ γ.d i := fun i hi => hc_d ⟨i, hi⟩
                have hca : ∀ i, M.σ b ≠ γ.a i := fun i hi => hc_a ⟨i, hi⟩
                have hstep : γ.unzipMap.σ (uOld b) = uOld (M.σ b) := by
                  change γ.rho (uOld (M.σ b)) = uOld (M.σ b); exact γ.rho_other_old hcd hca
                have hr : γ.unzipMap.MapReach (uOld b) (uOld (M.σ b)) := by
                  rw [← hstep]; exact γ.unzipMap.mapReach_σ (uOld b)
                rcases hc with h | h
                · exact Or.inl (γ.unzipMap.mapReach_trans h (γ.unzipMap.mapReach_symm hr))
                · exact Or.inr (γ.unzipMap.mapReach_trans h (γ.unzipMap.mapReach_symm hr))
  · exact Or.inl (γ.unzipMap_reach_left i).1
  · exact Or.inr (γ.unzipMap_reach_right i).1

/-- **THE DISCRETE JORDAN CURVE THEOREM**:
For ANY connected genus-0 combinatorial map `M` and ANY simple cycle `γ` of length `L ≥ 3`:
1. `uLeft 0` and `uRight 0` are in **DISJOINT** connected components of `γ.unzipMap`!
2. `γ.unzipMap.numComps = 2` and `γ.unzipMap.IsGenusZero`.
3. Restricting `γ.unzipMap` to `Int := {z // MapReach (uLeft 0) z}` and
   `Ext := {z // ¬ MapReach (uLeft 0) z}` (equivalently `{z // MapReach (uRight 0) z}`)
   yields TWO connected genus-0 combinatorial maps! -/
theorem unzipMap_jordan (hG : M.IsGenusZero) (hconn : ∀ x y : D, M.MapReach x y) :
    let l0 : UnzipDart D L := uLeft ⟨0, by have := γ.hL; omega⟩
    let r0 : UnzipDart D L := uRight ⟨0, by have := γ.hL; omega⟩
    ¬ γ.unzipMap.MapReach l0 r0 ∧
    γ.unzipMap.numComps = 2 ∧
    γ.unzipMap.IsGenusZero ∧
    (∀ z, γ.unzipMap.MapReach r0 z ↔ ¬ γ.unzipMap.MapReach l0 z) := by
  classical
  intro l0 r0
  have hne : Nonempty D := ⟨γ.d ⟨0, by have := γ.hL; omega⟩⟩
  have hCM : M.numComps = 1 := numComps_eq_one_of_connected hconn
  obtain ⟨hV, hE, hF⟩ := γ.unzipMap_counts
  have hχ : γ.unzipMap.eulerChar = 4 := by
    unfold IsGenusZero at hG
    unfold eulerChar at hG ⊢
    rw [hCM] at hG
    omega
  have hge2 : 2 ≤ γ.unzipMap.numComps := by
    have hle := γ.unzipMap.isGenusZero_le
    omega
  have hsub : Finset.univ.image γ.unzipMap.compSet ⊆ {γ.unzipMap.compSet l0, γ.unzipMap.compSet r0} := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨z, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases γ.unzipMap_every_dart_reaches_lr hconn z with hl | hr
    · left; exact compSet_eq_iff.mpr (γ.unzipMap.mapReach_symm hl)
    · right; exact compSet_eq_iff.mpr (γ.unzipMap.mapReach_symm hr)
  have hle2 : γ.unzipMap.numComps ≤ 2 := by
    calc γ.unzipMap.numComps
      _ ≤ ({γ.unzipMap.compSet l0, γ.unzipMap.compSet r0} : Finset _).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hC2 : γ.unzipMap.numComps = 2 := by omega
  have hdisj : ¬ γ.unzipMap.MapReach l0 r0 := by
    intro hlr
    have heq : γ.unzipMap.compSet l0 = γ.unzipMap.compSet r0 := compSet_eq_iff.mpr hlr
    have hsub1 : Finset.univ.image γ.unzipMap.compSet ⊆ {γ.unzipMap.compSet l0} := by
      simpa [heq] using hsub
    have hle1 : γ.unzipMap.numComps ≤ 1 := by
      calc γ.unzipMap.numComps
        _ ≤ ({γ.unzipMap.compSet l0} : Finset _).card := Finset.card_le_card hsub1
        _ = 1 := Finset.card_singleton _
    omega
  have hGZ : γ.unzipMap.IsGenusZero := by unfold IsGenusZero; omega
  have hiff : ∀ z, γ.unzipMap.MapReach r0 z ↔ ¬ γ.unzipMap.MapReach l0 z := by
    intro z
    constructor
    · intro hrz hlz
      exact hdisj (γ.unzipMap.mapReach_trans hlz (γ.unzipMap.mapReach_symm hrz))
    · intro hnot
      rcases γ.unzipMap_every_dart_reaches_lr hconn z with hl | hr
      · exact (hnot hl).elim
      · exact hr
  exact ⟨hdisj, hC2, hGZ, hiff⟩

/-- Classification of darts at vertex `v_i` of `γ`:
walking `M.σ` (CCW) from `γ.d i` stays in `Int` (`MapReach l0`) until hitting `γ.a i`! -/
lemma unzipMap_left_sector (i : Fin L) :
    ∀ (k : ℕ), (∀ t : ℕ, 1 ≤ t → t ≤ k → (M.σ ^ t) (γ.d i) ≠ γ.a i) →
      γ.unzipMap.MapReach (uLeft ⟨0, by have := γ.hL; omega⟩) (uOld ((M.σ ^ k) (γ.d i))) := by
  intro k
  induction k with
  | zero => intro _; simpa using (γ.unzipMap_reach_left i).2
  | succ m ih =>
    intro havoid
    have hrec := ih (fun t ht1 ht2 => havoid t ht1 (by omega))
    refine γ.unzipMap.mapReach_trans hrec ?_
    set x := (M.σ ^ m) (γ.d i)
    have hstep_val : (M.σ ^ (m + 1)) (γ.d i) = M.σ x := by rw [pow_succ', Perm.mul_apply]
    rw [hstep_val]
    have hsame_i : M.σ.SameCycle (M.σ x) (γ.d i) :=
      (Perm.SameCycle.symm ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast, hstep_val]⟩)
    by_cases hdi : M.σ x = γ.d i
    · rw [hdi]
      exact γ.unzipMap.mapReach_trans (γ.unzipMap.mapReach_symm hrec) (γ.unzipMap_reach_left i).2
    · have hnd : ∀ j : Fin L, M.σ x ≠ γ.d j := fun j hj => by
        have hij : i = j := γ.hdist i j (by rw [← hj]; exact hsame_i.symm)
        exact hdi (hij ▸ hj)
      have hna : ∀ j : Fin L, M.σ x ≠ γ.a j := fun j hj => by
        have hsame_ij : M.σ.SameCycle (γ.d i) (γ.d j) :=
          hsame_i.symm.trans (by rw [hj]; exact γ.sameCycle_a_d j)
        have hij : i = j := γ.hdist i j hsame_ij
        exact havoid (m + 1) (by omega) le_rfl (hstep_val.trans (hij ▸ hj))
      have hσ_eq : γ.unzipMap.σ (uOld x) = uOld (M.σ x) := by
        change γ.rho (uOld (M.σ x)) = uOld (M.σ x)
        exact γ.rho_other_old hnd hna
      rw [← hσ_eq]
      exact γ.unzipMap.mapReach_σ (uOld x)

/-- Classification of darts at vertex `v_i` of `γ`:
walking `M.σ` (CCW) from `γ.a i` stays in `Ext` (`MapReach r0`) until hitting `γ.d i`! -/
lemma unzipMap_right_sector (i : Fin L) :
    ∀ (k : ℕ), (∀ t : ℕ, 1 ≤ t → t ≤ k → (M.σ ^ t) (γ.a i) ≠ γ.d i) →
      γ.unzipMap.MapReach (uRight ⟨0, by have := γ.hL; omega⟩) (uOld ((M.σ ^ k) (γ.a i))) := by
  intro k
  induction k with
  | zero => intro _; simpa using (γ.unzipMap_reach_right i).2
  | succ m ih =>
    intro havoid
    have hrec := ih (fun t ht1 ht2 => havoid t ht1 (by omega))
    refine γ.unzipMap.mapReach_trans hrec ?_
    set x := (M.σ ^ m) (γ.a i)
    have hstep_val : (M.σ ^ (m + 1)) (γ.a i) = M.σ x := by rw [pow_succ', Perm.mul_apply]
    rw [hstep_val]
    have hsame_i : M.σ.SameCycle (M.σ x) (γ.d i) :=
      (Perm.SameCycle.symm ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast, hstep_val]⟩).trans (γ.sameCycle_a_d i)
    by_cases hai : M.σ x = γ.a i
    · rw [hai]
      exact γ.unzipMap.mapReach_trans (γ.unzipMap.mapReach_symm hrec) (γ.unzipMap_reach_right i).2
    · have hnd : ∀ j : Fin L, M.σ x ≠ γ.d j := fun j hj => by
        have hij : i = j := γ.hdist i j (by rw [← hj]; exact hsame_i.symm)
        exact havoid (m + 1) (by omega) le_rfl (hstep_val.trans (hij ▸ hj))
      have hna : ∀ j : Fin L, M.σ x ≠ γ.a j := fun j hj => by
        have hsame_ij : M.σ.SameCycle (γ.d i) (γ.d j) :=
          hsame_i.symm.trans (by rw [hj]; exact γ.sameCycle_a_d j)
        have hij : i = j := γ.hdist i j hsame_ij
        exact hai (hij ▸ hj)
      have hσ_eq : γ.unzipMap.σ (uOld x) = uOld (M.σ x) := by
        change γ.rho (uOld (M.σ x)) = uOld (M.σ x)
        exact γ.rho_other_old hnd hna
      rw [← hσ_eq]
      exact γ.unzipMap.mapReach_σ (uOld x)

end SimpleDartCycle

end UnzipCycle

/-! ### Edge Insertion & Leaf Insertion (Exact Inverses of `deleteEdge`) -/
section InsertEdge

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Exact equivalence between `D` and the remaining darts after deleting `Sum.inr false` from any
map `M'` on `D ⊕ Bool` where `M'.α (Sum.inr false) = Sum.inr true`. -/
def insertDelEquiv (M' : DartMap (D ⊕ Bool)) (hα : M'.α (Sum.inr false) = Sum.inr true) :
    D ≃ { z : D ⊕ Bool // z ≠ Sum.inr false ∧ z ≠ M'.α (Sum.inr false) } where
  toFun x := ⟨Sum.inl x, by simp, by rw [hα]; simp⟩
  invFun z := match z.1, z.2 with
    | Sum.inl x, _ => x
    | Sum.inr false, h => (h.1 rfl).elim
    | Sum.inr true, h => (h.2 hα.symm).elim
  left_inv _ := rfl
  right_inv := fun ⟨z, hz1, hz2⟩ => by
    rcases z with x | b
    · rfl
    · cases b
      · exact (hz1 rfl).elim
      · exact (hz2 hα.symm).elim

/-- Insert a new edge `{Sum.inr false, Sum.inr true}` into `M`, placing `Sum.inr false` right after
`p₁` in `σ` and `Sum.inr true` right after `p₂` in `σ` (requiring `p₁ ≠ p₂`). -/
def insertEdge (M : DartMap D) (p₁ p₂ : D) (_hne : p₁ ≠ p₂) : DartMap (D ⊕ Bool) where
  α := Equiv.Perm.sumCongr M.α (swap false true)
  σ := (Equiv.Perm.sumCongr M.σ 1) *
       swap (Sum.inl p₁) (Sum.inr false) *
       swap (Sum.inl p₂) (Sum.inr true)
  α_inv z := by
    rcases z with x | b
    · simp [M.α_inv]
    · cases b <;> simp
  α_no_fix z h := by
    rcases z with x | b
    · exact M.α_no_fix x (by simpa using h)
    · cases b <;> simp at h

lemma insertEdge_α_f (M : DartMap D) (p₁ p₂ : D) (hne : p₁ ≠ p₂) :
    (M.insertEdge p₁ p₂ hne).α (Sum.inr false) = Sum.inr true := by simp [insertEdge]

lemma insertEdge_σ_f (M : DartMap D) (p₁ p₂ : D) (hne : p₁ ≠ p₂) :
    (M.insertEdge p₁ p₂ hne).σ (Sum.inr false) = Sum.inl (M.σ p₁) := by
  dsimp only [insertEdge]
  rw [Perm.mul_apply, Perm.mul_apply]
  have h1 : swap (Sum.inl p₂) (Sum.inr true) (Sum.inr false) = Sum.inr false :=
    swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [h1, swap_apply_right]
  rfl

lemma insertEdge_σ_t (M : DartMap D) (p₁ p₂ : D) (hne : p₁ ≠ p₂) :
    (M.insertEdge p₁ p₂ hne).σ (Sum.inr true) = Sum.inl (M.σ p₂) := by
  dsimp only [insertEdge]
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right,
      swap_apply_of_ne_of_ne (fun h => hne (Sum.inl.inj h).symm) (by simp)]
  rfl

lemma insertEdge_σ_p₁ (M : DartMap D) (p₁ p₂ : D) (hne : p₁ ≠ p₂) :
    (M.insertEdge p₁ p₂ hne).σ (Sum.inl p₁) = Sum.inr false := by
  dsimp only [insertEdge]
  rw [Perm.mul_apply, Perm.mul_apply]
  have h1 : swap (Sum.inl p₂) (Sum.inr true) (Sum.inl p₁) = Sum.inl p₁ :=
    swap_apply_of_ne_of_ne (fun h => hne (Sum.inl.inj h)) (by simp)
  rw [h1, swap_apply_left]
  rfl

lemma insertEdge_σ_p₂ (M : DartMap D) (p₁ p₂ : D) (hne : p₁ ≠ p₂) :
    (M.insertEdge p₁ p₂ hne).σ (Sum.inl p₂) = Sum.inr true := by
  dsimp only [insertEdge]
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left,
      swap_apply_of_ne_of_ne (by simp) (by simp)]
  rfl

lemma insertEdge_σ_other (M : DartMap D) (p₁ p₂ : D) (hne : p₁ ≠ p₂)
    {x : D} (h1 : x ≠ p₁) (h2 : x ≠ p₂) :
    (M.insertEdge p₁ p₂ hne).σ (Sum.inl x) = Sum.inl (M.σ x) := by
  dsimp only [insertEdge]
  rw [Perm.mul_apply, Perm.mul_apply]
  have ha : swap (Sum.inl p₂) (Sum.inr true) (Sum.inl x) = Sum.inl x :=
    swap_apply_of_ne_of_ne (fun h => h2 (Sum.inl.inj h)) (by simp)
  rw [ha, swap_apply_of_ne_of_ne (fun h => h1 (Sum.inl.inj h)) (by simp)]
  rfl

lemma insertEdge_deleteEdge_eq (M : DartMap D) (p₁ p₂ : D) (hne : p₁ ≠ p₂) :
    (M.insertEdge p₁ p₂ hne).deleteEdge (Sum.inr false) =
      M.equivCongr (insertDelEquiv (M.insertEdge p₁ p₂ hne) (M.insertEdge_α_f p₁ p₂ hne)) := by
  let M' := M.insertEdge p₁ p₂ hne
  have hα_f : M'.α (Sum.inr false) = Sum.inr true := M.insertEdge_α_f p₁ p₂ hne
  have hσ_f : M'.σ (Sum.inr false) = Sum.inl (M.σ p₁) := M.insertEdge_σ_f p₁ p₂ hne
  have hσ_t : M'.σ (Sum.inr true) = Sum.inl (M.σ p₂) := M.insertEdge_σ_t p₁ p₂ hne
  have hσ_p₁ : M'.σ (Sum.inl p₁) = Sum.inr false := M.insertEdge_σ_p₁ p₁ p₂ hne
  have hσ_p₂ : M'.σ (Sum.inl p₂) = Sum.inr true := M.insertEdge_σ_p₂ p₁ p₂ hne
  have hα_ext : (M'.deleteEdge (Sum.inr false)).α =
      (M.equivCongr (insertDelEquiv M' hα_f)).α := by
    ext ⟨z, hz1, hz2⟩
    rcases z with x | b
    · change (M'.α * swap (Sum.inr false) (M'.α (Sum.inr false))) (Sum.inl x) = Sum.inl (M.α x)
      rw [hα_f, Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
    · cases b
      · exact (hz1 rfl).elim
      · exact (hz2 hα_f.symm).elim
  have hσ_ext : (M'.deleteEdge (Sum.inr false)).σ =
      (M.equivCongr (insertDelEquiv M' hα_f)).σ := by
    ext ⟨z, hz1, hz2⟩
    rcases z with x | b
    · change M'.deleteEdgeSigmaExt (Sum.inr false) (Sum.inl x) = Sum.inl (M.σ x)
      dsimp only [deleteEdgeSigmaExt]
      rw [hα_f]
      let σ₁ := swap (Sum.inr false) (M'.σ (Sum.inr false)) * M'.σ
      have hσ₁_t : σ₁ (Sum.inr true) = Sum.inl (M.σ p₂) := by
        dsimp only [σ₁]; rw [Perm.mul_apply, hσ_t, hσ_f]
        have h1 : (Sum.inl (M.σ p₂) : D ⊕ Bool) ≠ Sum.inr false := by simp
        have h2 : (Sum.inl (M.σ p₂) : D ⊕ Bool) ≠ Sum.inl (M.σ p₁) := fun h =>
          hne (M.σ.injective (Sum.inl.inj h).symm)
        rw [swap_apply_of_ne_of_ne h1 h2]
      change (swap (Sum.inr true) (σ₁ (Sum.inr true)) * σ₁) (Sum.inl x) = Sum.inl (M.σ x)
      by_cases hx1 : x = p₁
      · rw [hx1]
        have h1 : σ₁ (Sum.inl p₁) = Sum.inl (M.σ p₁) := by
          dsimp only [σ₁]; rw [Perm.mul_apply, hσ_p₁, swap_apply_left, hσ_f]
        rw [Perm.mul_apply, h1, hσ₁_t]
        have ha : (Sum.inl (M.σ p₁) : D ⊕ Bool) ≠ Sum.inr true := by simp
        have hb : (Sum.inl (M.σ p₁) : D ⊕ Bool) ≠ Sum.inl (M.σ p₂) := fun h =>
          hne (M.σ.injective (Sum.inl.inj h))
        rw [swap_apply_of_ne_of_ne ha hb]
      · by_cases hx2 : x = p₂
        · rw [hx2]
          have h1 : σ₁ (Sum.inl p₂) = Sum.inr true := by
            dsimp only [σ₁]; rw [Perm.mul_apply, hσ_p₂, hσ_f,
              swap_apply_of_ne_of_ne (by simp) (by simp)]
          rw [Perm.mul_apply, h1, hσ₁_t, swap_apply_left]
        · have h1 : σ₁ (Sum.inl x) = Sum.inl (M.σ x) := by
            dsimp only [σ₁]; rw [Perm.mul_apply, M.insertEdge_σ_other p₁ p₂ hne hx1 hx2, hσ_f]
            have ha : (Sum.inl (M.σ x) : D ⊕ Bool) ≠ Sum.inr false := by simp
            have hb : (Sum.inl (M.σ x) : D ⊕ Bool) ≠ Sum.inl (M.σ p₁) := fun h =>
              hx1 (M.σ.injective (Sum.inl.inj h))
            rw [swap_apply_of_ne_of_ne ha hb]
          rw [Perm.mul_apply, h1, hσ₁_t]
          have ha : (Sum.inl (M.σ x) : D ⊕ Bool) ≠ Sum.inr true := by simp
          have hb : (Sum.inl (M.σ x) : D ⊕ Bool) ≠ Sum.inl (M.σ p₂) := fun h =>
            hx2 (M.σ.injective (Sum.inl.inj h))
          rw [swap_apply_of_ne_of_ne ha hb]
    · cases b
      · exact (hz1 rfl).elim
      · exact (hz2 hα_f.symm).elim
  have htype : ∀ (A B : DartMap { z : D ⊕ Bool // z ≠ Sum.inr false ∧ z ≠ M'.α (Sum.inr false) }),
      A.α = B.α → A.σ = B.σ → A = B := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
  exact htype _ _ hα_ext hσ_ext

/-- **Face-Splitting Chord Insertion**: inserting an edge between two distinct darts `p₁ ≠ p₂`
in the SAME face `M.φ.SameCycle p₁ p₂` preserves `IsGenusZero`, `numVerts`, `numComps`,
increases `numEdges` by 1, and increases `numFaces` by 1! -/
theorem insertEdge_sameFace (M : DartMap D) (p₁ p₂ : D) (hne : p₁ ≠ p₂)
    (hface : M.φ.SameCycle p₁ p₂) :
    let M' := M.insertEdge p₁ p₂ hne
    M'.numVerts = M.numVerts ∧
    M'.numEdges = M.numEdges + 1 ∧
    M'.numFaces = M.numFaces + 1 ∧
    M'.numComps = M.numComps ∧
    (M.IsGenusZero → M'.IsGenusZero) ∧
    M'.σ.SameCycle (Sum.inl p₁) (Sum.inr false) ∧
    M'.σ.SameCycle (Sum.inl p₂) (Sum.inr true) := by
  intro M'
  let e := insertDelEquiv M' (M.insertEdge_α_f p₁ p₂ hne)
  have hdel : M'.deleteEdge (Sum.inr false) = M.equivCongr e :=
    M.insertEdge_deleteEdge_eq p₁ p₂ hne
  have heq_counts := M.equivCongr_counts e
  rw [← hdel] at heq_counts
  obtain ⟨hV, hE, hF⟩ := M'.deleteEdge_counts (Sum.inr false)
  have hα_f : M'.α (Sum.inr false) = Sum.inr true := M.insertEdge_α_f p₁ p₂ hne
  have hσ_p₁ : M'.σ (Sum.inl p₁) = Sum.inr false := M.insertEdge_σ_p₁ p₁ p₂ hne
  have hσ_p₂ : M'.σ (Sum.inl p₂) = Sum.inr true := M.insertEdge_σ_p₂ p₁ p₂ hne
  have hσ_f : M'.σ (Sum.inr false) = Sum.inl (M.σ p₁) := M.insertEdge_σ_f p₁ p₂ hne
  have hσ_t : M'.σ (Sum.inr true) = Sum.inl (M.σ p₂) := M.insertEdge_σ_t p₁ p₂ hne
  have hσ_inv_f : M'.σ⁻¹ (Sum.inr false) = Sum.inl p₁ := by
    apply M'.σ.injective; simpa using hσ_p₁.symm
  have hσ_inv_t : M'.σ⁻¹ (Sum.inr true) = Sum.inl p₂ := by
    apply M'.σ.injective; simpa using hσ_p₂.symm
  have hσf_ne : M'.σ (Sum.inr false) ≠ Sum.inr false := by rw [hσ_f]; simp
  have hσ1t_ne : (swap (Sum.inr false) (M'.σ (Sum.inr false)) * M'.σ) (Sum.inr true) ≠ Sum.inr true := by
    rw [Perm.mul_apply, hσ_t, hσ_f]
    have h1 : (Sum.inl (M.σ p₂) : D ⊕ Bool) ≠ Sum.inr false := by simp
    have h2 : (Sum.inl (M.σ p₂) : D ⊕ Bool) ≠ Sum.inl (M.σ p₁) := fun h =>
      hne (M.σ.injective (Sum.inl.inj h).symm)
    rw [swap_apply_of_ne_of_ne h1 h2]; simp
  have hp1 : M'.σ⁻¹ (Sum.inr false) ≠ Sum.inr false ∧ M'.σ⁻¹ (Sum.inr false) ≠ M'.α (Sum.inr false) := by
    rw [hσ_inv_f, hα_f]; simp
  have hp2 : M'.σ⁻¹ (M'.α (Sum.inr false)) ≠ Sum.inr false ∧ M'.σ⁻¹ (M'.α (Sum.inr false)) ≠ M'.α (Sum.inr false) := by
    rw [hα_f, hσ_inv_t]; simp
  have hreach_M : M.MapReach p₁ p₂ := M.mapReach_of_sameCycle_φ hface
  have hreach_del : (M'.deleteEdge (Sum.inr false)).MapReach
      ⟨M'.σ⁻¹ (Sum.inr false), hp1⟩ ⟨M'.σ⁻¹ (M'.α (Sum.inr false)), hp2⟩ := by
    have h1 : (⟨M'.σ⁻¹ (Sum.inr false), hp1⟩ : { z // z ≠ Sum.inr false ∧ z ≠ M'.α (Sum.inr false) }) = e p₁ :=
      Subtype.ext hσ_inv_f
    have h2 : (⟨M'.σ⁻¹ (M'.α (Sum.inr false)), hp2⟩ : { z // z ≠ Sum.inr false ∧ z ≠ M'.α (Sum.inr false) }) = e p₂ := by
      apply Subtype.ext; change M'.σ⁻¹ (M'.α (Sum.inr false)) = Sum.inl p₂; rw [hα_f, hσ_inv_t]
    rw [h1, h2, hdel]
    exact (M.equivCongr_mapReach e p₁ p₂).mpr hreach_M
  have hC : (M'.deleteEdge (Sum.inr false)).numComps = M'.numComps :=
    ((M'.deleteEdge_numComps_cases (Sum.inr false)).2.2.2 hp1 hp2).1 hreach_del
  have hnot_φ : ¬ M'.φ.SameCycle (Sum.inr false) (M'.α (Sum.inr false)) := by
    rw [hα_f]
    have hφ_f : M'.φ (Sum.inr false) = Sum.inl p₂ := by
      dsimp only [DartMap.φ]; rw [Perm.mul_apply, hα_f, hσ_inv_t]
    have hφ_old : ∀ x : D, M'.φ (Sum.inl x) =
        if M.φ x = p₁ then Sum.inr false
        else if M.φ x = p₂ then Sum.inr true
        else Sum.inl (M.φ x) := by
      intro x
      apply M'.σ.injective
      have h1 : M'.σ (M'.φ (Sum.inl x)) = Sum.inl (M.α x) := by
        simp [DartMap.φ, M', insertEdge]
      rw [h1]
      split_ifs with hx1 hx2
      · rw [hσ_f, ← hx1]; simp [DartMap.φ]
      · rw [hσ_t, ← hx2]; simp [DartMap.φ]
      · rw [M.insertEdge_σ_other p₁ p₂ hne hx1 hx2]; simp [DartMap.φ]
    have hpos : ∃ m : ℕ, 0 < m ∧ (M.φ ^ m) p₂ = p₁ := by
      obtain ⟨k, hk⟩ := hface.symm.exists_nat_pow_eq
      cases k with
      | zero => exact (hne hk.symm).elim
      | succ k' => exact ⟨k' + 1, Nat.succ_pos _, hk⟩
    let m := Nat.find hpos
    have hm_spec : 0 < m ∧ (M.φ ^ m) p₂ = p₁ := Nat.find_spec hpos
    have hm_min : ∀ i, 0 < i → i < m → (M.φ ^ i) p₂ ≠ p₁ := fun i hi1 hi2 h =>
      Nat.find_min hpos hi2 ⟨hi1, h⟩
    have hm_no_p2 : ∀ i, 0 < i → i < m → (M.φ ^ i) p₂ ≠ p₂ := by
      intro i hi1 hi2 hp2'
      have : (M.φ ^ (m - i)) p₂ = p₁ := by
        have := hm_spec.2
        rw [show m = (m - i) + i by omega, pow_add, Perm.mul_apply, hp2'] at this
        exact this
      exact Nat.find_min hpos (by omega : m - i < m) ⟨by omega, this⟩
    have hM'φ : ∀ k : ℕ, 1 ≤ k → k ≤ m → (M'.φ ^ k) (Sum.inr false) = Sum.inl ((M.φ ^ (k - 1)) p₂) := by
      intro k hk1 hkm
      induction k with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simpa using hφ_f
        | succ r' =>
          rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega), hφ_old]
          simp only [Nat.add_sub_cancel]
          have hstep : M.φ ((M.φ ^ r') p₂) = (M.φ ^ (r' + 1)) p₂ := by rw [pow_succ', Perm.mul_apply]
          rw [hstep]
          have hn1 : (M.φ ^ (r' + 1)) p₂ ≠ p₁ := hm_min (r' + 1) (by omega) (by omega)
          have hn2 : (M.φ ^ (r' + 1)) p₂ ≠ p₂ := hm_no_p2 (r' + 1) (by omega) (by omega)
          simp [hn1, hn2]
    have hperiod : (M'.φ ^ (m + 1)) (Sum.inr false) = Sum.inr false := by
      rw [pow_succ', Perm.mul_apply, hM'φ m hm_spec.1 le_rfl, hφ_old]
      have hstep : M.φ ((M.φ ^ (m - 1)) p₂) = (M.φ ^ m) p₂ := by
        rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]
      rw [hstep, hm_spec.2]
      simp
    intro hsame
    obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
    have hmod : (M'.φ ^ k) (Sum.inr false) = (M'.φ ^ (k % (m + 1))) (Sum.inr false) := by
      have hdiv := Nat.div_add_mod k (m + 1)
      conv_lhs => rw [← hdiv, add_comm, pow_add]
      rw [Perm.mul_apply]
      have hmul : ∀ q : ℕ, (M'.φ ^ ((m + 1) * q)) (Sum.inr false) = Sum.inr false := by
        intro q; induction q with
        | zero => simp
        | succ q' ihq => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hperiod, ihq]
      rw [hmul]
    rw [hmod] at hk
    have hrem : k % (m + 1) < m + 1 := Nat.mod_lt k (by omega)
    by_cases h0 : k % (m + 1) = 0
    · rw [h0] at hk; simp at hk
    · rw [hM'φ (k % (m + 1)) (by omega) (by omega)] at hk
      cases hk
  simp only [hα_f, hσf_ne, hσ1t_ne, ↓reduceIte] at hV hE hF
  rw [hα_f] at hnot_φ
  simp only [hnot_φ, ↓reduceIte] at hF
  obtain ⟨hVc, hEc, hFc, hCc⟩ := heq_counts
  refine ⟨by omega, by omega, by omega, by omega, fun hG => ?_,
    ⟨1, by simpa using hσ_p₁⟩, ⟨1, by simpa using hσ_p₂⟩⟩
  unfold IsGenusZero eulerChar at hG ⊢
  omega

/-- **Component-Bridging Edge Insertion**: inserting an edge between `p₁` and `p₂` in DIFFERENT
connected components (`¬ M.MapReach p₁ p₂`) preserves `IsGenusZero`, `numVerts`, increases
`numEdges` by 1, decreases `numFaces` by 1, and decreases `numComps` by 1! -/
theorem insertEdge_diffComp (M : DartMap D) (p₁ p₂ : D)
    (hnot : ¬ M.MapReach p₁ p₂) :
    have hne : p₁ ≠ p₂ := fun h => hnot (h ▸ M.mapReach_refl p₁)
    let M' := M.insertEdge p₁ p₂ hne
    M'.numVerts = M.numVerts ∧
    M'.numEdges = M.numEdges + 1 ∧
    M'.numFaces + 1 = M.numFaces ∧
    M'.numComps + 1 = M.numComps ∧
    (M.IsGenusZero → M'.IsGenusZero) ∧
    M'.σ.SameCycle (Sum.inl p₁) (Sum.inr false) ∧
    M'.σ.SameCycle (Sum.inl p₂) (Sum.inr true) := by
  intro hne M'
  let e := insertDelEquiv M' (M.insertEdge_α_f p₁ p₂ hne)
  have hdel : M'.deleteEdge (Sum.inr false) = M.equivCongr e :=
    M.insertEdge_deleteEdge_eq p₁ p₂ hne
  have heq_counts := M.equivCongr_counts e
  rw [← hdel] at heq_counts
  obtain ⟨hV, hE, hF⟩ := M'.deleteEdge_counts (Sum.inr false)
  have hα_f : M'.α (Sum.inr false) = Sum.inr true := M.insertEdge_α_f p₁ p₂ hne
  have hσ_p₁ : M'.σ (Sum.inl p₁) = Sum.inr false := M.insertEdge_σ_p₁ p₁ p₂ hne
  have hσ_p₂ : M'.σ (Sum.inl p₂) = Sum.inr true := M.insertEdge_σ_p₂ p₁ p₂ hne
  have hσ_f : M'.σ (Sum.inr false) = Sum.inl (M.σ p₁) := M.insertEdge_σ_f p₁ p₂ hne
  have hσ_t : M'.σ (Sum.inr true) = Sum.inl (M.σ p₂) := M.insertEdge_σ_t p₁ p₂ hne
  have hσ_inv_f : M'.σ⁻¹ (Sum.inr false) = Sum.inl p₁ := by
    apply M'.σ.injective; simpa using hσ_p₁.symm
  have hσ_inv_t : M'.σ⁻¹ (Sum.inr true) = Sum.inl p₂ := by
    apply M'.σ.injective; simpa using hσ_p₂.symm
  have hσf_ne : M'.σ (Sum.inr false) ≠ Sum.inr false := by rw [hσ_f]; simp
  have hσ1t_ne : (swap (Sum.inr false) (M'.σ (Sum.inr false)) * M'.σ) (Sum.inr true) ≠ Sum.inr true := by
    rw [Perm.mul_apply, hσ_t, hσ_f]
    have h1 : (Sum.inl (M.σ p₂) : D ⊕ Bool) ≠ Sum.inr false := by simp
    have h2 : (Sum.inl (M.σ p₂) : D ⊕ Bool) ≠ Sum.inl (M.σ p₁) := fun h =>
      hne (M.σ.injective (Sum.inl.inj h).symm)
    rw [swap_apply_of_ne_of_ne h1 h2]; simp
  have hp1 : M'.σ⁻¹ (Sum.inr false) ≠ Sum.inr false ∧ M'.σ⁻¹ (Sum.inr false) ≠ M'.α (Sum.inr false) := by
    rw [hσ_inv_f, hα_f]; simp
  have hp2 : M'.σ⁻¹ (M'.α (Sum.inr false)) ≠ Sum.inr false ∧ M'.σ⁻¹ (M'.α (Sum.inr false)) ≠ M'.α (Sum.inr false) := by
    rw [hα_f, hσ_inv_t]; simp
  have hnot_del : ¬ (M'.deleteEdge (Sum.inr false)).MapReach
      ⟨M'.σ⁻¹ (Sum.inr false), hp1⟩ ⟨M'.σ⁻¹ (M'.α (Sum.inr false)), hp2⟩ := by
    intro hreach
    have h1 : (⟨M'.σ⁻¹ (Sum.inr false), hp1⟩ : { z // z ≠ Sum.inr false ∧ z ≠ M'.α (Sum.inr false) }) = e p₁ :=
      Subtype.ext hσ_inv_f
    have h2 : (⟨M'.σ⁻¹ (M'.α (Sum.inr false)), hp2⟩ : { z // z ≠ Sum.inr false ∧ z ≠ M'.α (Sum.inr false) }) = e p₂ := by
      apply Subtype.ext; change M'.σ⁻¹ (M'.α (Sum.inr false)) = Sum.inl p₂; rw [hα_f, hσ_inv_t]
    rw [h1, h2, hdel] at hreach
    exact hnot ((M.equivCongr_mapReach e p₁ p₂).mp hreach)
  have hC : (M'.deleteEdge (Sum.inr false)).numComps = M'.numComps + 1 :=
    ((M'.deleteEdge_numComps_cases (Sum.inr false)).2.2.2 hp1 hp2).2 hnot_del
  have hsame_φ : M'.φ.SameCycle (Sum.inr false) (M'.α (Sum.inr false)) := by
    by_contra hnot_φ
    exact hnot_del (M'.deleteEdge_not_sameCycle_φ_imp_reach (Sum.inr false) hp1 hp2 hnot_φ)
  simp only [hα_f, hσf_ne, hσ1t_ne, ↓reduceIte] at hV hE hF
  rw [hα_f] at hsame_φ
  simp only [hsame_φ, ↓reduceIte] at hF
  obtain ⟨hVc, hEc, hFc, hCc⟩ := heq_counts
  refine ⟨by omega, by omega, by omega, by omega, fun hG => ?_,
    ⟨1, by simpa using hσ_p₁⟩, ⟨1, by simpa using hσ_p₂⟩⟩
  unfold IsGenusZero eulerChar at hG ⊢
  omega

/-- Insert a pendant leaf edge `{Sum.inr false, Sum.inr true}` into `M` attached right after `p₁`
in `σ`, with `Sum.inr true` as a brand-new degree-1 vertex inside the face of `p₁`. -/
def insertLeaf (M : DartMap D) (p₁ : D) : DartMap (D ⊕ Bool) where
  α := Equiv.Perm.sumCongr M.α (swap false true)
  σ := (Equiv.Perm.sumCongr M.σ 1) * swap (Sum.inl p₁) (Sum.inr false)
  α_inv z := by
    rcases z with x | b
    · simp [M.α_inv]
    · cases b <;> simp
  α_no_fix z h := by
    rcases z with x | b
    · exact M.α_no_fix x (by simpa using h)
    · cases b <;> simp at h

lemma insertLeaf_α_f (M : DartMap D) (p₁ : D) :
    (M.insertLeaf p₁).α (Sum.inr false) = Sum.inr true := by simp [insertLeaf]

lemma insertLeaf_σ_f (M : DartMap D) (p₁ : D) :
    (M.insertLeaf p₁).σ (Sum.inr false) = Sum.inl (M.σ p₁) := by
  dsimp only [insertLeaf]; rw [Perm.mul_apply, swap_apply_right]; rfl

lemma insertLeaf_σ_t (M : DartMap D) (p₁ : D) :
    (M.insertLeaf p₁).σ (Sum.inr true) = Sum.inr true := by
  dsimp only [insertLeaf]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]; rfl

lemma insertLeaf_σ_p₁ (M : DartMap D) (p₁ : D) :
    (M.insertLeaf p₁).σ (Sum.inl p₁) = Sum.inr false := by
  dsimp only [insertLeaf]; rw [Perm.mul_apply, swap_apply_left]; rfl

lemma insertLeaf_σ_other (M : DartMap D) (p₁ : D) {x : D} (hx : x ≠ p₁) :
    (M.insertLeaf p₁).σ (Sum.inl x) = Sum.inl (M.σ x) := by
  dsimp only [insertLeaf]
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h => hx (Sum.inl.inj h)) (by simp)]
  rfl

lemma insertLeaf_deleteEdge_eq (M : DartMap D) (p₁ : D) :
    (M.insertLeaf p₁).deleteEdge (Sum.inr false) =
      M.equivCongr (insertDelEquiv (M.insertLeaf p₁) (M.insertLeaf_α_f p₁)) := by
  let M' := M.insertLeaf p₁
  have hα_f : M'.α (Sum.inr false) = Sum.inr true := M.insertLeaf_α_f p₁
  have hσ_f : M'.σ (Sum.inr false) = Sum.inl (M.σ p₁) := M.insertLeaf_σ_f p₁
  have hσ_t : M'.σ (Sum.inr true) = Sum.inr true := M.insertLeaf_σ_t p₁
  have hσ_p₁ : M'.σ (Sum.inl p₁) = Sum.inr false := M.insertLeaf_σ_p₁ p₁
  have hα_ext : (M'.deleteEdge (Sum.inr false)).α =
      (M.equivCongr (insertDelEquiv M' hα_f)).α := by
    ext ⟨z, hz1, hz2⟩
    rcases z with x | b
    · change (M'.α * swap (Sum.inr false) (M'.α (Sum.inr false))) (Sum.inl x) = Sum.inl (M.α x)
      rw [hα_f, Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
    · cases b
      · exact (hz1 rfl).elim
      · exact (hz2 hα_f.symm).elim
  have hσ_ext : (M'.deleteEdge (Sum.inr false)).σ =
      (M.equivCongr (insertDelEquiv M' hα_f)).σ := by
    ext ⟨z, hz1, hz2⟩
    rcases z with x | b
    · change M'.deleteEdgeSigmaExt (Sum.inr false) (Sum.inl x) = Sum.inl (M.σ x)
      dsimp only [deleteEdgeSigmaExt]
      rw [hα_f]
      let σ₁ := swap (Sum.inr false) (M'.σ (Sum.inr false)) * M'.σ
      have hσ₁_t : σ₁ (Sum.inr true) = Sum.inr true := by
        dsimp only [σ₁]; rw [Perm.mul_apply, hσ_t, hσ_f, swap_apply_of_ne_of_ne (by simp) (by simp)]
      change (swap (Sum.inr true) (σ₁ (Sum.inr true)) * σ₁) (Sum.inl x) = Sum.inl (M.σ x)
      rw [hσ₁_t, Perm.mul_apply, swap_self, Equiv.refl_apply]
      by_cases hx : x = p₁
      · subst hx; dsimp only [σ₁]; rw [Perm.mul_apply, hσ_p₁, swap_apply_left, hσ_f]
      · dsimp only [σ₁]; rw [Perm.mul_apply, M.insertLeaf_σ_other p₁ hx, hσ_f]
        have ha : (Sum.inl (M.σ x) : D ⊕ Bool) ≠ Sum.inr false := by simp
        have hb : (Sum.inl (M.σ x) : D ⊕ Bool) ≠ Sum.inl (M.σ p₁) := fun h =>
          hx (M.σ.injective (Sum.inl.inj h))
        rw [swap_apply_of_ne_of_ne ha hb]
    · cases b
      · exact (hz1 rfl).elim
      · exact (hz2 hα_f.symm).elim
  have htype : ∀ (A B : DartMap { z : D ⊕ Bool // z ≠ Sum.inr false ∧ z ≠ M'.α (Sum.inr false) }),
      A.α = B.α → A.σ = B.σ → A = B := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
  exact htype _ _ hα_ext hσ_ext

/-- **Leaf Insertion**: attaching a new degree-1 vertex inside the face of `p₁` preserves
`IsGenusZero`, `numFaces`, `numComps`, increases `numVerts` and `numEdges` by 1, and places
`Sum.inr true` inside the same `φ`-orbit as `Sum.inl p₁` (and every dart of `p₁`'s face)! -/
theorem insertLeaf_props (M : DartMap D) (p₁ : D) :
    let M' := M.insertLeaf p₁
    M'.numVerts = M.numVerts + 1 ∧
    M'.numEdges = M.numEdges + 1 ∧
    M'.numFaces = M.numFaces ∧
    M'.numComps = M.numComps ∧
    (M.IsGenusZero → M'.IsGenusZero) ∧
    M'.φ (Sum.inr false) = Sum.inr true ∧
    M'.φ (Sum.inr true) = Sum.inl p₁ ∧
    (∀ x : D, M.φ.SameCycle p₁ x → M'.φ.SameCycle (Sum.inr true) (Sum.inl x)) := by
  intro M'
  let e := insertDelEquiv M' (M.insertLeaf_α_f p₁)
  have hdel : M'.deleteEdge (Sum.inr false) = M.equivCongr e := M.insertLeaf_deleteEdge_eq p₁
  have heq_counts := M.equivCongr_counts e
  rw [← hdel] at heq_counts
  obtain ⟨hV, hE, hF⟩ := M'.deleteEdge_counts (Sum.inr false)
  have hα_f : M'.α (Sum.inr false) = Sum.inr true := M.insertLeaf_α_f p₁
  have hα_t : M'.α (Sum.inr true) = Sum.inr false := by simp [M', insertLeaf]
  have hσ_f : M'.σ (Sum.inr false) = Sum.inl (M.σ p₁) := M.insertLeaf_σ_f p₁
  have hσ_t : M'.σ (Sum.inr true) = Sum.inr true := M.insertLeaf_σ_t p₁
  have hσ_p₁ : M'.σ (Sum.inl p₁) = Sum.inr false := M.insertLeaf_σ_p₁ p₁
  have hσ_inv_f : M'.σ⁻¹ (Sum.inr false) = Sum.inl p₁ := by
    apply M'.σ.injective; simpa using hσ_p₁.symm
  have hσ_inv_t : M'.σ⁻¹ (Sum.inr true) = Sum.inr true := by
    apply M'.σ.injective; simpa using hσ_t.symm
  have hφ_f : M'.φ (Sum.inr false) = Sum.inr true := by
    dsimp only [DartMap.φ]; rw [Perm.mul_apply, hα_f, hσ_inv_t]
  have hφ_t : M'.φ (Sum.inr true) = Sum.inl p₁ := by
    dsimp only [DartMap.φ]; rw [Perm.mul_apply, hα_t, hσ_inv_f]
  have hσf_ne : M'.σ (Sum.inr false) ≠ Sum.inr false := by rw [hσ_f]; simp
  have hσ1t_eq : (swap (Sum.inr false) (M'.σ (Sum.inr false)) * M'.σ) (Sum.inr true) = Sum.inr true := by
    rw [Perm.mul_apply, hσ_t, hσ_f, swap_apply_of_ne_of_ne (by simp) (by simp)]
  have hsame_φ : M'.φ.SameCycle (Sum.inr false) (M'.α (Sum.inr false)) := by
    rw [hα_f]; exact ⟨1, by simpa using hφ_f⟩
  have hp1 : M'.σ⁻¹ (Sum.inr false) ≠ Sum.inr false ∧ M'.σ⁻¹ (Sum.inr false) ≠ M'.α (Sum.inr false) := by
    rw [hσ_inv_f, hα_f]; simp
  have hp2 : ¬ (M'.σ⁻¹ (M'.α (Sum.inr false)) ≠ Sum.inr false ∧ M'.σ⁻¹ (M'.α (Sum.inr false)) ≠ M'.α (Sum.inr false)) := by
    rw [hα_f, hσ_inv_t]; simp
  have hC : (M'.deleteEdge (Sum.inr false)).numComps = M'.numComps :=
    (M'.deleteEdge_numComps_cases (Sum.inr false)).2.1 ⟨hp1, hp2⟩
  simp only [hα_f, hσf_ne, hσ1t_eq, ↓reduceIte] at hV hE hF
  rw [hα_f] at hsame_φ
  simp only [hsame_φ, ↓reduceIte] at hF
  obtain ⟨hVc, hEc, hFc, hCc⟩ := heq_counts
  have hφ_old : ∀ x : D, M'.φ (Sum.inl x) =
      if M.φ x = p₁ then Sum.inr false else Sum.inl (M.φ x) := by
    intro x
    apply M'.σ.injective
    have h1 : M'.σ (M'.φ (Sum.inl x)) = Sum.inl (M.α x) := by
      simp [DartMap.φ, M', insertLeaf]
    rw [h1]
    split_ifs with hx1
    · rw [hσ_f, ← hx1]; simp [DartMap.φ]
    · rw [M.insertLeaf_σ_other p₁ hx1]; simp [DartMap.φ]
  have hsame_face : ∀ x : D, M.φ.SameCycle p₁ x → M'.φ.SameCycle (Sum.inr true) (Sum.inl x) := by
    intro x hx
    obtain ⟨k, rfl⟩ := hx.exists_nat_pow_eq
    have hstep : ∀ n : ℕ, M'.φ.SameCycle (Sum.inr true) (Sum.inl ((M.φ ^ n) p₁)) := by
      intro n
      induction n with
      | zero => exact ⟨1, by simpa using hφ_t⟩
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        refine ih.trans ?_
        have hstep' := hφ_old ((M.φ ^ m) p₁)
        by_cases hm : M.φ ((M.φ ^ m) p₁) = p₁
        · rw [hm]
          have h1 : M'.φ.SameCycle (Sum.inl ((M.φ ^ m) p₁)) (Sum.inr false) :=
            ⟨1, by simpa [hm] using hstep'⟩
          have h2 : M'.φ.SameCycle (Sum.inr false) (Sum.inr true) := ⟨1, by simpa using hφ_f⟩
          have h3 : M'.φ.SameCycle (Sum.inr true) (Sum.inl p₁) := ⟨1, by simpa using hφ_t⟩
          exact h1.trans (h2.trans h3)
        · simp only [hm, ↓reduceIte] at hstep'
          exact ⟨1, by simpa using hstep'⟩
    exact hstep k
  refine ⟨by omega, by omega, by omega, by omega, fun hG => ?_, hφ_f, hφ_t, hsame_face⟩
  unfold IsGenusZero eulerChar at hG ⊢
  omega

end InsertEdge

end DartMap

end OuterplanarPartition
