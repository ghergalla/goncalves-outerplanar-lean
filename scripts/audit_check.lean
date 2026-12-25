import OuterplanarPartition.Main

/-!
`scripts/audit_check.lean`: standalone independent audit of `OuterplanarPartition`.
Lives outside the library and verifies:
1. Top-level signature and definitions (`planar_outerthickness_le_two`, `IsPlanar`, `IsOuterplanar`).
2. Edge-set and pointwise equivalence of `Disjoint A B ∧ A ⊔ B = G`.
3. Independent specification of `Crosses` (including shared endpoints).
4. Concrete sanity checks:
   - `K4` is planar (`K4_isPlanar`), NOT outerplanar (`K4_not_isOuterplanar`), and any outerplanar
     bipartition of `K4` has both parts nonempty (`K4_both_parts_nonempty`).
   - Both Kuratowski obstructions `K5` (`K5_not_isPlanar`) and `K3,3` (`K33_not_isPlanar`) are
     rejected by `IsPlanar`.
   - Renaming / adding isolated vertices preserves `IsPlanar` (`isPlanar_map_iff`).
   - `IsOuterplanar G → IsPlanar G` (`isPlanar_of_isOuterplanar`), plus small/empty/disconnected
     graphs (`Fin 0`, `Fin 1`, `Fin 2`, `⊥`, and a mixed disconnected graph on `Fin 9`).
5. Environment-wide sweep of every constant across all `OuterplanarPartition` modules confirming
   zero custom axioms, zero `opaque`/`unsafe`/`partial`/`implemented_by`/`extern` declarations,
   and that the union of axioms across the entire library is a subset of
   `{propext, Classical.choice, Quot.sound}`.
-/

open Equiv SimpleGraph OuterplanarPartition

namespace AuditCheck

/-! ## 1. Signature & Definitions -/

set_option pp.explicit true in
#check @OuterplanarPartition.planar_outerthickness_le_two
#print OuterplanarPartition.IsPlanar
#print OuterplanarPartition.GenusZeroMap
#print OuterplanarPartition.IsOuterplanar

example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : OuterplanarPartition.IsPlanar G) :
    ∃ A B : SimpleGraph V,
      Disjoint A B ∧ A ⊔ B = G ∧
      OuterplanarPartition.IsOuterplanar A ∧
      OuterplanarPartition.IsOuterplanar B :=
  OuterplanarPartition.planar_outerthickness_le_two G hG

/-! ## 2. Edge-Set & Pointwise Bipartition Equivalence -/

theorem edge_partition_restated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsPlanar G) :
    ∃ A B : SimpleGraph V,
      A.edgeSet ∩ B.edgeSet = ∅ ∧ A.edgeSet ∪ B.edgeSet = G.edgeSet ∧
      IsOuterplanar A ∧ IsOuterplanar B := by
  obtain ⟨A, B, hd, hs, hA, hB⟩ := planar_outerthickness_le_two G hG
  refine ⟨A, B, ?_, ?_, hA, hB⟩
  · rw [← SimpleGraph.edgeSet_inf, disjoint_iff.mp hd, SimpleGraph.edgeSet_bot]
  · rw [← SimpleGraph.edgeSet_sup, hs]

/-- Pointwise: every edge of `G` lies in exactly one part; no edge is invented. -/
theorem edge_partition_pointwise {V : Type*} (G A B : SimpleGraph V) :
    (Disjoint A B ∧ A ⊔ B = G) ↔
      ∀ u v, (G.Adj u v ↔ (A.Adj u v ∨ B.Adj u v)) ∧ ¬ (A.Adj u v ∧ B.Adj u v) := by
  constructor
  · rintro ⟨hd, rfl⟩ u v
    refine ⟨SimpleGraph.sup_adj _ _ _ _, fun h => ?_⟩
    have := disjoint_iff_inf_le.mp hd
    exact this (show (A ⊓ B).Adj u v from h)
  · intro h
    refine ⟨disjoint_iff_inf_le.mpr fun u v huv => ((h u v).2 huv).elim, ?_⟩
    ext u v; exact ((h u v).1).symm

/-! ## 3. Independent Specification of `Crosses` -/

/-- Independent spec: exactly one endpoint strictly inside the open arc `(min a b, max a b)` and
the other strictly outside the closed arc. Shared endpoints therefore never cross. -/
theorem crosses_spec (a b c d : ℕ) :
    Crosses a b c d ↔
      ((min a b < c ∧ c < max a b) ∧ (d < min a b ∨ max a b < d)) ∨
      ((min a b < d ∧ d < max a b) ∧ (c < min a b ∨ max a b < c)) := by
  unfold Crosses; omega

theorem crosses_shared_endpoint (a b c d : ℕ) (h : a = c ∨ a = d ∨ b = c ∨ b = d) :
    ¬ Crosses a b c d := by unfold Crosses; omega

example : Crosses 0 2 1 3 ∧ Crosses 2 0 1 3 ∧ Crosses 0 2 3 1 ∧ Crosses 1 3 0 2 ∧ Crosses 3 1 2 0 := by
  unfold Crosses; omega
example : ¬ Crosses 0 3 1 2 ∧ ¬ Crosses 0 1 2 3 ∧ ¬ Crosses 0 2 2 3 ∧ ¬ Crosses 0 2 0 2 := by
  unfold Crosses; omega

/-! ## 4. Orbit Counting Certificate & Concrete Sanity Checks (`K4`, `K5`, `K3,3`) -/

theorem numOrbits_of_label {D : Type*} [Fintype D] [DecidableEq D] (π : Perm D) (k : ℕ)
    (c : D → Fin k) (rep : Fin k → D) (hrep : ∀ i, c (rep i) = i) (hinv : ∀ x, c (π x) = c x)
    (hreach : ∀ x, ∃ n : ℕ, (π ^ n) (rep (c x)) = x) : numOrbits π = k := by
  classical
  have hs : ∀ x y, π.SameCycle x y ↔ c x = c y := by
    intro x y
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction n with
      | zero => rfl
      | succ m ih => rw [pow_succ', Perm.mul_apply, hinv]; exact ih
    · intro h
      obtain ⟨n, hn⟩ := hreach x
      obtain ⟨m, hm⟩ := hreach y
      have h1 : π.SameCycle (rep (c x)) x := ⟨(n : ℤ), by rw [zpow_natCast]; exact hn⟩
      have h2 : π.SameCycle (rep (c y)) y := ⟨(m : ℤ), by rw [zpow_natCast]; exact hm⟩
      rw [← h] at h2
      exact h1.symm.trans h2
  have himg : Finset.univ.image (orbitSet π) = Finset.univ.image (fun i => orbitSet π (rep i)) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c x, orbitSet_eq_iff.mpr ((hs _ _).mpr (hrep _))⟩
    · rintro ⟨i, rfl⟩; exact ⟨rep i, rfl⟩
  have hinj : Function.Injective (fun i => orbitSet π (rep i)) := by
    intro i j h
    have := (hs _ _).mp (orbitSet_eq_iff.mp h)
    rwa [hrep, hrep] at this
  have : numOrbits π = (Finset.univ.image (orbitSet π)).card := by unfold numOrbits; congr!
  rw [this, himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- `K4` is planar, by writing down an explicit rotation system and counting orbits against the
raw definition: `V = 4, E = 6, F = 4, C = 1`, so `4 - 6 + 4 = 2 * 1`. -/
def nxt : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]]
def prv : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]]

theorem nxt_ne : ∀ u v : Fin 4, u ≠ v → u ≠ nxt u v := by decide
theorem prv_ne : ∀ u v : Fin 4, u ≠ v → u ≠ prv u v := by decide
theorem prv_nxt : ∀ u v : Fin 4, prv u (nxt u v) = v := by decide
theorem nxt_prv : ∀ u v : Fin 4, nxt u (prv u v) = v := by decide

abbrev K4 : SimpleGraph (Fin 4) := ⊤

def σ4 : Perm (GraphDart K4) where
  toFun d := ⟨(d.1.1, nxt d.1.1 d.1.2), nxt_ne _ _ d.2⟩
  invFun d := ⟨(d.1.1, prv d.1.1 d.1.2), prv_ne _ _ d.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (prv_nxt _ _))
  right_inv _ := Subtype.ext (Prod.ext rfl (nxt_prv _ _))

def dart4 (u v : Fin 4) (h : u ≠ v) : GraphDart K4 := ⟨(u, v), h⟩

theorem σ4_trans (d₁ d₂ : GraphDart K4) (h : d₁.1.1 = d₂.1.1) : σ4.SameCycle d₁ d₂ := by
  suffices ∃ n : ℕ, (σ4 ^ n) d₁ = d₂ by
    obtain ⟨n, hn⟩ := this; exact ⟨(n : ℤ), by rw [zpow_natCast]; exact hn⟩
  obtain ⟨⟨u, v⟩, h1⟩ := d₁
  obtain ⟨⟨u', w⟩, h2⟩ := d₂
  obtain rfl : u = u' := h
  have key : ∀ u v w : Fin 4, u ≠ v → u ≠ w → w = v ∨ w = nxt u v ∨ w = nxt u (nxt u v) := by decide
  rcases key u v w h1 h2 with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem K4_numVerts : (toDartMapOfSigma K4 σ4).numVerts = 4 := by
  refine numOrbits_of_label σ4 4 (fun d => d.1.1)
    ![dart4 0 1 (by decide), dart4 1 0 (by decide), dart4 2 0 (by decide), dart4 3 0 (by decide)]
    (by intro i; fin_cases i <;> rfl) (fun _ => rfl) (fun x => ?_)
  obtain ⟨n, hn⟩ := (σ4_trans (![dart4 0 1 (by decide), dart4 1 0 (by decide), dart4 2 0 (by decide),
    dart4 3 0 (by decide)] x.1.1) x (by
      obtain ⟨⟨u, v⟩, h⟩ := x; fin_cases u <;> rfl)).exists_nat_pow_eq
  exact ⟨n, hn⟩

/-- Edge labels for `K4`. -/
def elab4 : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]
/-- Face labels for `K4`. -/
def flab4 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 1, 2], ![2, 0, 0, 3], ![0, 3, 0, 1], ![1, 2, 3, 0]]

theorem K4_numEdges : (toDartMapOfSigma K4 σ4).numEdges = 6 := by
  refine numOrbits_of_label (dartAlpha K4) 6 (fun d => elab4 d.1.1 d.1.2)
    ![dart4 0 1 (by decide), dart4 0 2 (by decide), dart4 0 3 (by decide),
      dart4 1 2 (by decide), dart4 1 3 (by decide), dart4 2 3 (by decide)]
    (by intro i; fin_cases i <;> rfl) ?_ ?_
  · rintro ⟨⟨u, v⟩, h⟩
    exact (by decide : ∀ u v : Fin 4, elab4 v u = elab4 u v) u v
  · rintro ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;>
      first | exact (h rfl).elim | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

theorem K4_numFaces : (toDartMapOfSigma K4 σ4).numFaces = 4 := by
  refine numOrbits_of_label (toDartMapOfSigma K4 σ4).φ 4 (fun d => flab4 d.1.1 d.1.2)
    ![dart4 0 1 (by decide), dart4 0 2 (by decide), dart4 0 3 (by decide), dart4 1 3 (by decide)]
    (by intro i; fin_cases i <;> rfl) ?_ ?_
  · rintro ⟨⟨u, v⟩, h⟩
    exact (by decide : ∀ u v : Fin 4, u ≠ v → flab4 v (prv v u) = flab4 u v) u v h
  · rintro ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;>
      first | exact (h rfl).elim | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

theorem K4_numComps : (toDartMapOfSigma K4 σ4).numComps = 1 := by
  have : Nonempty (GraphDart K4) := ⟨dart4 0 1 (by decide)⟩
  apply DartMap.numComps_eq_one_of_connected
  intro x y
  have hσ : ∀ a b : GraphDart K4, a.1.1 = b.1.1 → (toDartMapOfSigma K4 σ4).MapReach a b :=
    fun a b h => DartMap.mapReach_of_sameCycle_σ _ (σ4_trans a b h)
  by_cases h : x.1.1 = y.1.1
  · exact hσ x y h
  · let e : GraphDart K4 := dart4 x.1.1 y.1.1 h
    exact DartMap.mapReach_trans _ (hσ x e rfl)
      (DartMap.mapReach_trans _ (DartMap.mapReach_α _ e) (hσ _ y rfl))

theorem K4_isPlanar : IsPlanar (⊤ : SimpleGraph (Fin 4)) :=
  ⟨{ σ := σ4
     σ_fst := fun _ => rfl
     σ_trans := σ4_trans
     genus_zero := by
      unfold DartMap.IsGenusZero DartMap.eulerChar
      rw [K4_numVerts, K4_numEdges, K4_numFaces, K4_numComps]; norm_num }⟩

theorem K4_not_isOuterplanar : ¬ IsOuterplanar (⊤ : SimpleGraph (Fin 4)) := by
  rintro ⟨π, h⟩
  have hc : 4 = Fintype.card (Fin 4) := by simp
  let f : Fin 4 → Fin 4 := fun i => π.symm (Fin.cast hc i)
  have hf : ∀ i j : Fin 4, i ≠ j → (⊤ : SimpleGraph (Fin 4)).Adj (f i) (f j) :=
    fun i j hij he => hij (Fin.cast_injective hc (π.symm.injective he))
  have hp : ∀ i : Fin 4, (π (f i)).val = i.val := fun i => by
    change (π (π.symm (Fin.cast hc i))).val = i.val
    rw [Equiv.apply_symm_apply]; rfl
  have := h (hf 0 2 (by decide)) (hf 1 3 (by decide))
  rw [hp, hp, hp, hp] at this
  exact this (by unfold Crosses; decide)

theorem K5_not_isPlanar : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) :=
  not_isPlanar_K5 (S := Finset.univ) (by simp) (fun _ _ _ _ h => h)

theorem K4_apply : ∃ A B : SimpleGraph (Fin 4), Disjoint A B ∧ A ⊔ B = ⊤ ∧
    IsOuterplanar A ∧ IsOuterplanar B :=
  planar_outerthickness_le_two ⊤ K4_isPlanar

/-- The conclusion has content on `K4`: neither part can be empty. -/
theorem K4_both_parts_nonempty (A B : SimpleGraph (Fin 4)) (hs : A ⊔ B = ⊤)
    (hA : IsOuterplanar A) (hB : IsOuterplanar B) : A ≠ ⊥ ∧ B ≠ ⊥ := by
  constructor
  · rintro rfl; rw [bot_sup_eq] at hs; exact K4_not_isOuterplanar (hs ▸ hB)
  · rintro rfl; rw [sup_bot_eq] at hs; exact K4_not_isOuterplanar (hs ▸ hA)

/-! ## 5. Structural Edge-Case Checks & `K3,3` Non-Planarity -/

/-- Renaming vertices and adding isolated vertices never changes `IsPlanar`. -/
theorem isPlanar_map_iff {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) (G : SimpleGraph V) : IsPlanar (G.map f) ↔ IsPlanar G := by
  classical
  let F : GraphDart G → GraphDart (G.map f) := fun d =>
    ⟨(f d.1.1, f d.1.2), (SimpleGraph.map_adj_apply).mpr d.2⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ he
      have h1 : f a = f c := congrArg (fun z : GraphDart (G.map f) => z.1.1) he
      have h2 : f b = f d := congrArg (fun z : GraphDart (G.map f) => z.1.2) he
      exact Subtype.ext (Prod.ext (f.injective h1) (f.injective h2))
    · rintro ⟨⟨x, y⟩, h⟩
      obtain ⟨a, b, hab, h1, h2⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      exact ⟨⟨(a, b), hab⟩, Subtype.ext (Prod.ext h1 h2)⟩
  let e : GraphDart G ≃ GraphDart (G.map f) := Equiv.ofBijective F hF
  have he1 : ∀ d, (e d).1.1 = f d.1.1 := fun _ => rfl
  have hα : ∀ d, e (dartAlpha G d) = dartAlpha (G.map f) (e d) := fun _ => rfl
  have hα' : e.permCongr (dartAlpha G) = dartAlpha (G.map f) := by
    ext1 d; rw [Equiv.permCongr_apply, hα, e.apply_symm_apply]
  have hαs : e.symm.permCongr (dartAlpha (G.map f)) = dartAlpha G := by
    rw [← hα']; ext1 d; simp [Equiv.permCongr_apply]
  have hsame : ∀ {D₁ D₂ : Type _} (e : D₁ ≃ D₂) (π : Perm D₁) (a b : D₁),
      π.SameCycle a b → (e.permCongr π).SameCycle (e a) (e b) := by
    rintro D₁ D₂ e π a _ ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have : (e.permCongr π) ^ n = e.permCongr (π ^ n) := (map_zpow e.permCongrHom π n).symm
    rw [this]; simp [Equiv.permCongr_apply]
  have hsame' : ∀ {D₁ D₂ : Type _} (e : D₁ ≃ D₂) (π : Perm D₂) (a b : D₂),
      π.SameCycle a b → (e.symm.permCongr π).SameCycle (e.symm a) (e.symm b) := by
    rintro D₁ D₂ e π a _ ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have : (e.symm.permCongr π) ^ n = e.symm.permCongr (π ^ n) := (map_zpow e.symm.permCongrHom π n).symm
    rw [this]; simp [Equiv.permCongr_apply]
  constructor
  · rintro ⟨M⟩
    refine ⟨{ σ := e.symm.permCongr M.σ, σ_fst := fun d => ?_, σ_trans := fun a b h => ?_, genus_zero := ?_ }⟩
    · apply f.injective
      rw [← he1, ← he1, Equiv.permCongr_apply, e.apply_symm_apply, Equiv.symm_symm, M.σ_fst]
    · have := hsame' e M.σ (e a) (e b) (M.σ_trans _ _ (by rw [he1, he1, h]))
      simpa using this
    · have h := (DartMap.equivCongr_isGenusZero e.symm (toDartMapOfSigma (G.map f) M.σ)).mpr M.genus_zero
      have heq : (toDartMapOfSigma (G.map f) M.σ).equivCongr e.symm =
          toDartMapOfSigma G (e.symm.permCongr M.σ) := by
        simp only [DartMap.equivCongr, toDartMapOfSigma]; congr
      exact heq ▸ h
  · rintro ⟨M⟩
    refine ⟨{ σ := e.permCongr M.σ, σ_fst := fun d => ?_, σ_trans := fun a b h => ?_, genus_zero := ?_ }⟩
    · obtain ⟨d, rfl⟩ := e.surjective d
      rw [Equiv.permCongr_apply, e.symm_apply_apply, he1, he1, M.σ_fst]
    · obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      rw [he1, he1] at h
      exact hsame e M.σ a b (M.σ_trans _ _ (f.injective h))
    · have h := (DartMap.equivCongr_isGenusZero e (toDartMapOfSigma G M.σ)).mpr M.genus_zero
      have heq : (toDartMapOfSigma G M.σ).equivCongr e =
          toDartMapOfSigma (G.map f) (e.permCongr M.σ) := by
        simp only [DartMap.equivCongr, toDartMapOfSigma]; congr
      exact heq ▸ h

/-- Outerplanar implies planar under the library's two independent definitions. -/
theorem isPlanar_of_isOuterplanar {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : IsOuterplanar G) : IsPlanar G := by
  have h1 := (isOuterplanar_iff_planar_apex G).mp h
  rw [← isPlanar_map_iff (Function.Embedding.some) G]
  refine h1.mono ?_
  intro x y hxy
  obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hxy
  exact hab

-- Edge cases: empty, 1-vertex, 2-vertex, and edgeless graphs.
example (G : SimpleGraph (Fin 0)) : IsPlanar G := isPlanar_of_isOuterplanar G (isOuterplanar_of_card_le_three G (by simp))
example (G : SimpleGraph (Fin 1)) : IsPlanar G := isPlanar_of_isOuterplanar G (isOuterplanar_of_card_le_three G (by simp))
example (G : SimpleGraph (Fin 2)) : IsPlanar G := isPlanar_of_isOuterplanar G (isOuterplanar_of_card_le_three G (by simp))
example {V : Type*} [Fintype V] [DecidableEq V] : IsPlanar (⊥ : SimpleGraph V) :=
  isPlanar_of_isOuterplanar _ isOuterplanar_bot

/-- Two disjoint triangles, a pendant path, and an isolated vertex on `Fin 9`:
disconnected, with degree-1 and degree-0 vertices. -/
def mixed : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun a b =>
    (a, b) ∈ ([(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(5,6),(6,7)] : List (Fin 9 × Fin 9))
instance : DecidableRel mixed.Adj := fun a b => by unfold mixed; infer_instance

theorem mixed_isPlanar : IsPlanar mixed := by
  apply isPlanar_of_isOuterplanar
  rw [isOuterplanar_iff_emb_nat]
  refine ⟨⟨Fin.val, Fin.val_injective⟩, ?_⟩
  intro u v x y h1 h2 hc
  have key : ∀ u v : Fin 9, mixed.Adj u v → (min u.val v.val, max u.val v.val) ∈
      ([(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(5,6),(6,7)] : List (ℕ × ℕ)) := by decide
  have k1 := key u v h1
  have k2 := key x y h2
  change Crosses u.val v.val x.val y.val at hc
  unfold Crosses at hc
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k1 k2
  omega

/-- `k * #orbits ≤ #darts` when every orbit has at least `k` elements. -/
theorem mul_numOrbits_le {D : Type*} [Fintype D] [DecidableEq D] (π : Perm D) (k : ℕ)
    (h : ∀ d, k ≤ (orbitSet π d).card) : k * numOrbits π ≤ Fintype.card D := by
  classical
  have h0 : numOrbits π = (Finset.univ.image (orbitSet π)).card := by unfold numOrbits; congr!
  have hdisj : ∀ S ∈ Finset.univ.image (orbitSet π), ∀ T ∈ Finset.univ.image (orbitSet π), S ≠ T →
      Disjoint (id S) (id T) := by
    intro S hS T hT hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hT
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => hne (orbitSet_eq_iff.mpr ?_)
    exact (mem_orbitSet.mp hz1).trans (mem_orbitSet.mp hz2).symm
  have h1 := Finset.card_biUnion hdisj
  have h2 : ((Finset.univ.image (orbitSet π)).biUnion id).card ≤ Fintype.card D := Finset.card_le_univ _
  have h3 := Finset.card_nsmul_le_sum (Finset.univ.image (orbitSet π)) (fun S => (id S).card) k (by
    intro S hS; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS; exact h a)
  rw [smul_eq_mul] at h3
  rw [h0, mul_comm]; omega

/-- `K_{3,3}` as a graph on `Fin 6` (parity classes). -/
abbrev K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun a b => a.val % 2 ≠ b.val % 2

theorem K33_adj (a b : Fin 6) : K33.Adj a b ↔ a.val % 2 ≠ b.val % 2 := by
  simp only [K33, SimpleGraph.fromRel_adj]; constructor
  · rintro ⟨_, h | h⟩ <;> omega
  · intro h; exact ⟨fun e => h (by rw [e]), Or.inl h⟩

/-- The other Kuratowski obstruction `K_{3,3}` is also rejected by `IsPlanar`. -/
theorem K33_not_isPlanar : ¬ IsPlanar K33 := by
  classical
  rintro ⟨M⟩
  have hV : M.toDartMap.numVerts = 6 := by
    rw [M.toDartMap_numVerts]
    have : GenusZeroMap.activeVerts K33 = Finset.univ := by
      ext v; simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      simp only [K33_adj]; revert v; decide
    rw [this]; rfl
  have hcard : Fintype.card (GraphDart K33) = 18 := by
    have h1 : Fintype.card (GraphDart K33) =
        (Finset.univ.filter fun p : Fin 6 × Fin 6 => p.1.val % 2 ≠ p.2.val % 2).card := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => K33_adj p.1 p.2)
    rw [h1]; decide
  have hE : 2 * M.toDartMap.numEdges = 18 := by
    rw [← hcard]; exact two_mul_numOrbits_involution M.toDartMap.α_inv M.toDartMap.α_no_fix
  have : Nonempty (GraphDart K33) := ⟨⟨(0, 1), (K33_adj _ _).mpr (by decide)⟩⟩
  have hreach : ∀ a b : Fin 6, K33.Reachable a b := by
    have h0 : ∀ a b : Fin 6, a.val % 2 ≠ b.val % 2 → K33.Reachable a b := fun a b h =>
      SimpleGraph.Adj.reachable ((K33_adj a b).mpr h)
    intro a b
    by_cases h : a.val % 2 = b.val % 2
    · obtain ⟨c, hc⟩ : ∃ c : Fin 6, a.val % 2 ≠ c.val % 2 := by clear h; revert a; decide
      exact (h0 a c hc).trans (h0 c b (by omega))
    · exact h0 a b h
  have hC : M.toDartMap.numComps = 1 :=
    DartMap.numComps_eq_one_of_connected fun a b => (M.toDartMap_mapReach_iff a b).mpr (hreach _ _)
  -- Faces have even length and never length 2 (min degree 3), hence length ≥ 4.
  have hF : 4 * M.toDartMap.numFaces ≤ 18 := by
    rw [← hcard]
    refine mul_numOrbits_le M.φ 4 fun d => ?_
    have par : ∀ x : GraphDart K33, x.1.1.val % 2 ≠ (M.φ x).1.1.val % 2 := fun x => by
      rw [M.φ_fst]; exact (K33_adj _ _).mp x.2
    have ne1 : ∀ x, M.φ x ≠ x := M.φ_ne_self
    have ne2 : ∀ x, M.φ (M.φ x) ≠ x := by
      intro x hx
      have hfix := M.φ_sq_eq_self_imp_deg_one x hx
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin 6, x.1.2.val % 2 ≠ w.val % 2 ∧ w ≠ x.1.1 := by
        generalize x.1.2 = p; generalize x.1.1 = q; revert p q; decide
      obtain ⟨n, hn⟩ := (M.σ_trans (dartAlpha K33 x) ⟨(x.1.2, w), (K33_adj _ _).mpr hw1⟩ rfl).exists_nat_pow_eq
      have hp : ∀ j : ℕ, (M.σ ^ j) (dartAlpha K33 x) = dartAlpha K33 x := by
        intro j; induction j with
        | zero => rfl
        | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
      rw [hp] at hn
      exact hw2 (congrArg (fun z : GraphDart K33 => z.1.2) hn).symm
    have ne3 : M.φ (M.φ (M.φ d)) ≠ d := fun h => by
      have a := par d; have b := par (M.φ d); have c := par (M.φ (M.φ d)); rw [h] at c; omega
    have hsub : ({d, M.φ d, M.φ (M.φ d), M.φ (M.φ (M.φ d))} : Finset (GraphDart K33)) ⊆ orbitSet M.φ d := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_orbitSet]
      rcases hx with rfl | rfl | rfl | rfl
      · exact Perm.SameCycle.rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have h4 : ({d, M.φ d, M.φ (M.φ d), M.φ (M.φ (M.φ d))} : Finset (GraphDart K33)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (ne1 _).symm]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(ne1 _).symm, (ne2 _).symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(ne1 _).symm, (ne2 _).symm, ne3.symm⟩
    rw [← h4]; exact Finset.card_le_card hsub
  have hG : M.toDartMap.IsGenusZero := M.genus_zero
  unfold DartMap.IsGenusZero DartMap.eulerChar at hG
  omega

/-! ## 6. Axioms -/

#print axioms OuterplanarPartition.planar_outerthickness_le_two
#print axioms OuterplanarPartition.planarTriangulation_outerthickness_le_two
#print axioms OuterplanarPartition.property_17
#print axioms OuterplanarPartition.property_13
#print axioms OuterplanarPartition.property_14
#print axioms OuterplanarPartition.isOuterplanar_iff_planar_apex
#print axioms OuterplanarPartition.not_isPlanar_K5
#print axioms K4_isPlanar
#print axioms K4_not_isOuterplanar
#print axioms K5_not_isPlanar
#print axioms K4_apply
#print axioms K33_not_isPlanar
#print axioms isPlanar_map_iff
#print axioms isPlanar_of_isOuterplanar
#print axioms mixed_isPlanar

/-! ## 7. Environment-Wide Sweep of Every Library Constant -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut mods : Nat := 0
  let mut bad : Array Name := #[]
  let mut axs : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless m.getRoot == `OuterplanarPartition do continue
    mods := mods + 1
    for c in env.header.moduleData[i]!.constNames do
      let some ci := env.find? c | throwError "missing constant {c}"
      n := n + 1
      match ci with
      | ConstantInfo.axiomInfo _ => bad := bad.push c
      | ConstantInfo.opaqueInfo _ => bad := bad.push c
      | ConstantInfo.thmInfo _ => thms := thms + 1
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then bad := bad.push c
      if (Lean.Compiler.getImplementedBy? env c).isSome || Lean.isExtern env c then bad := bad.push c
      for a in ← liftCoreM (collectAxioms c) do axs := axs.insert a
  logInfo m!"library modules: {mods}, constants: {n}, theorems: {thms}"
  logInfo m!"axiom / opaque / unsafe / partial / implemented_by / extern constants: {bad}"
  logInfo m!"union of axioms over every library constant: {axs.toList}"

end AuditCheck
