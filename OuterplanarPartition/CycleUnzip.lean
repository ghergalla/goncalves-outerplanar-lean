import OuterplanarPartition.GraphMap

/-!
# Triangles and Cycle Unzipping on Genus-0 Graph Maps

This module builds two core combinatorial primitives on top of `GraphMap` and `DartMapOps`:
1. **`Tri V`** (3-element subsets of `V`) and `GenusZeroMap.triOfFaceDart` for triangular faces.
2. **`GenusZeroMap.unzipCycle`**: given a connected `GenusZeroMap G` and a simple cycle `C`
   (`3 ≤ C.length`, `C.Nodup`, consecutive cyclic edges in `G`), applies `SimpleDartCycle.unzipMap_jordan`
   and `restrictClosed_split` to produce BOTH the interior genus-0 map `(G_int, M_int)` (with CW face `C`)
   and the exterior genus-0 map `(G_ext, M_ext)` (with CCW face `C`), together with:
   - exact graph decomposition (`G_int ⊔ G_ext = G`, `G_int ⊓ G_ext = cycleGraph C`),
   - exact vertex decomposition (`activeVerts G_int ∩ activeVerts G_ext = C.toFinset`),
   - discrete Jordan separation (no edge of `G` connects `Int \ C` to `Ext \ C`),
   - exact face partition (every face of `M` lies entirely in `Int` or entirely in `Ext`),
   - exact edge-count identity (`|E(G_int)| + |E(G_ext)| = |E(G)| + |C|`),
   - CCW/CW sector lemmas at vertices of `C`.
-/

namespace OuterplanarPartition

open Equiv SimpleGraph
open scoped Classical

noncomputable section

/-! ### Section 1: Triangles and Triangular Faces -/
section Triangles

variable {V : Type*} [DecidableEq V]

/-- Unordered triangle (3-element subset of `V`), used both for inner faces and stellation f-vertices. -/
abbrev Tri (V : Type*) [DecidableEq V] := { s : Finset V // s.card = 3 }

/-- Construct a `Tri V` from three pairwise distinct vertices. -/
def mkTri {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Tri V :=
  ⟨{a, b, c}, by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩

lemma mkTri_val {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (mkTri hab hac hbc).1 = {a, b, c} := rfl

lemma mem_mkTri {a b c x : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x ∈ (mkTri hab hac hbc).1 ↔ x = a ∨ x = b ∨ x = c := by
  simp [mkTri]

lemma tri_eq_of_subset {t₁ t₂ : Tri V} (h : t₁.1 ⊆ t₂.1) : t₁ = t₂ :=
  Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [t₁.2, t₂.2]))

lemma mkTri_perm_12 {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mkTri hab hac hbc = mkTri hab.symm hbc hac := by
  apply Subtype.ext; ext x; simp only [mkTri, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma mkTri_perm_cyc {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mkTri hab hac hbc = mkTri hbc hab.symm hac.symm := by
  apply Subtype.ext; ext x; simp only [mkTri, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma mkTri_perm_rev {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mkTri hab hac hbc = mkTri hac hab hbc.symm := by
  apply Subtype.ext; ext x; simp only [mkTri, Finset.mem_insert, Finset.mem_singleton]; tauto

end Triangles

section FaceTriangles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- In a face of length 3 (`(orbitSet M.φ d).card = 3`), `M.φ^3 d = d`. -/
lemma GenusZeroMap.φ_cube_eq_self (M : GenusZeroMap G) (d : GraphDart G)
    (hcard : (orbitSet M.φ d).card = 3) :
    M.φ (M.φ (M.φ d)) = d := by
  have h1 : M.φ d ≠ d := M.φ_ne_self d
  have h2 : M.φ (M.φ d) ≠ d := by
    intro hsq
    have hsub : orbitSet M.φ d ⊆ {d, M.φ d} := by
      intro x hx
      obtain ⟨k, rfl⟩ := (mem_orbitSet.mp hx).exists_nat_pow_eq
      clear hx
      have hpow : ∀ n : ℕ, (M.φ ^ n) d = if n % 2 = 0 then d else M.φ d := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply, ih]
          by_cases hm : m % 2 = 0
          · have : (m + 1) % 2 = 1 := by omega
            simp [hm, this]
          · have : (m + 1) % 2 = 0 := by omega
            simp [hm, this, hsq]
      rw [hpow]; split_ifs <;> simp
    have hle : (orbitSet M.φ d).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have h3 : M.φ (M.φ d) ≠ M.φ d := fun h => h1 (M.φ.injective h)
  have hsub3 : ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart G)) ⊆ orbitSet M.φ d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_orbitSet]
    rcases hx with rfl | rfl | rfl
    · exact Perm.SameCycle.rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, by change (M.φ * M.φ) d = M.φ (M.φ d); rfl⟩
  have hcard3 : ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart G)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]), Finset.card_pair h3.symm]
  have heq : ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart G)) = orbitSet M.φ d :=
    Finset.eq_of_subset_of_card_le hsub3 (by omega)
  have hmem : M.φ (M.φ (M.φ d)) ∈ ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart G)) := by
    rw [heq, mem_orbitSet]
    exact ⟨3, by change (M.φ * (M.φ * M.φ)) d = M.φ (M.φ (M.φ d)); rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact h
  · exact absurd (M.φ.injective h) h2
  · exact absurd (M.φ.injective (M.φ.injective h)) h1

/-- Exact dart list of a triangular face. -/
lemma GenusZeroMap.orbitSet_eq_triple (M : GenusZeroMap G) (d : GraphDart G)
    (hcard : (orbitSet M.φ d).card = 3) :
    orbitSet M.φ d = {d, M.φ d, M.φ (M.φ d)} := by
  have h1 : M.φ d ≠ d := M.φ_ne_self d
  have hcube := M.φ_cube_eq_self d hcard
  have h2 : M.φ (M.φ d) ≠ d := fun h => by
    rw [h] at hcube; exact h1 hcube
  have h3 : M.φ (M.φ d) ≠ M.φ d := fun h => h1 (M.φ.injective h)
  have hsub3 : ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart G)) ⊆ orbitSet M.φ d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_orbitSet]
    rcases hx with rfl | rfl | rfl
    · exact Perm.SameCycle.rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, by change (M.φ * M.φ) d = M.φ (M.φ d); rfl⟩
  have hcard3 : ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart G)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]), Finset.card_pair h3.symm]
  exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm

/-- The three vertices of a triangular face `(a → b → c → a)` are pairwise distinct and pairwise adjacent. -/
lemma GenusZeroMap.triFace_props (M : GenusZeroMap G) (d : GraphDart G)
    (hcard : (orbitSet M.φ d).card = 3) :
    let a := d.1.1
    let b := d.1.2
    let c := (M.φ d).1.2
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
    (M.φ d).1 = (b, c) ∧ (M.φ (M.φ d)).1 = (c, a) ∧
    (orbitSet M.φ d).image (fun e => e.1.1) = {a, b, c} := by
  have hcube := M.φ_cube_eq_self d hcard
  have hfst1 : (M.φ d).1.1 = d.1.2 := M.φ_fst d
  have hfst2 : (M.φ (M.φ d)).1.1 = (M.φ d).1.2 := M.φ_fst (M.φ d)
  have hfst3 : (M.φ (M.φ (M.φ d))).1.1 = (M.φ (M.φ d)).1.2 := M.φ_fst (M.φ (M.φ d))
  rw [hcube] at hfst3
  have hab : G.Adj d.1.1 d.1.2 := d.2
  have hbc : G.Adj d.1.2 (M.φ d).1.2 := hfst1 ▸ (M.φ d).2
  have hca : G.Adj (M.φ d).1.2 d.1.1 := hfst2 ▸ hfst3 ▸ (M.φ (M.φ d)).2
  have hne_ab : d.1.1 ≠ d.1.2 := G.ne_of_adj hab
  have hne_bc : d.1.2 ≠ (M.φ d).1.2 := G.ne_of_adj hbc
  have hne_ca : (M.φ d).1.2 ≠ d.1.1 := G.ne_of_adj hca
  refine ⟨hne_ab, hne_ca.symm, hne_bc, hab, hbc, hca, ?_, ?_, ?_⟩
  · exact Prod.ext hfst1 rfl
  · exact Prod.ext hfst2 hfst3.symm
  · rw [M.orbitSet_eq_triple d hcard]
    simp only [Finset.image_insert, Finset.image_singleton, hfst1, hfst2]

/-- The `Tri V` associated to a triangular face dart `d`. -/
def GenusZeroMap.triOfFaceDart (M : GenusZeroMap G) (d : GraphDart G)
    (hcard : (orbitSet M.φ d).card = 3) : Tri V :=
  ⟨(orbitSet M.φ d).image (fun e => e.1.1), by
    have hp := M.triFace_props d hcard
    rw [hp.2.2.2.2.2.2.2.2, Finset.card_insert_of_notMem (by simp [hp.1, hp.2.1]),
        Finset.card_pair hp.2.2.1]⟩

lemma GenusZeroMap.triOfFaceDart_eq_mkTri (M : GenusZeroMap G) (d : GraphDart G)
    (hcard : (orbitSet M.φ d).card = 3) :
    (M.triOfFaceDart d hcard).1 = {d.1.1, d.1.2, (M.φ d).1.2} :=
  (M.triFace_props d hcard).2.2.2.2.2.2.2.2

lemma GenusZeroMap.triOfFaceDart_sameCycle (M : GenusZeroMap G) {d₁ d₂ : GraphDart G}
    (h1 : (orbitSet M.φ d₁).card = 3) (h2 : (orbitSet M.φ d₂).card = 3)
    (hs : M.φ.SameCycle d₁ d₂) :
    M.triOfFaceDart d₁ h1 = M.triOfFaceDart d₂ h2 := by
  apply Subtype.ext
  change (orbitSet M.φ d₁).image _ = (orbitSet M.φ d₂).image _
  rw [orbitSet_eq_iff.mpr hs]

/-- Under `M.mirror`, `M.mirror.φ d = dartAlpha G (M.φ⁻¹ (dartAlpha G d))`! -/
lemma GenusZeroMap.mirror_φ_apply (M : GenusZeroMap G) (d : GraphDart G) :
    M.mirror.φ d = dartAlpha G (M.φ⁻¹ (dartAlpha G d)) := by
  change (M.σ⁻¹⁻¹ * dartAlpha G) d = dartAlpha G ((M.σ⁻¹ * dartAlpha G)⁻¹ (dartAlpha G d))
  rw [inv_inv, mul_inv_rev, inv_inv]
  have hα_inv : (dartAlpha G)⁻¹ = dartAlpha G := by
    apply Equiv.Perm.ext; intro x
    apply (dartAlpha G).injective
    have h1 : dartAlpha G ((dartAlpha G)⁻¹ x) = x := Equiv.apply_symm_apply (dartAlpha G) x
    rw [h1, dartAlpha_inv]
  rw [hα_inv]
  simp only [Perm.mul_apply, dartAlpha_inv]

/-- `M.mirror.φ` has the exact same orbit lengths as `M.φ` (conjugate to `M.φ⁻¹` via `dartAlpha G`)! -/
lemma GenusZeroMap.mirror_orbitSet_eq (M : GenusZeroMap G) (d : GraphDart G) :
    orbitSet M.mirror.φ d = (orbitSet M.φ (dartAlpha G d)).image (dartAlpha G) := by
  have hconj : M.mirror.φ = (dartAlpha G).permCongr M.φ⁻¹ := by
    apply Equiv.Perm.ext; intro x
    rw [M.mirror_φ_apply, Equiv.permCongr_apply]
    have hα_inv : (dartAlpha G).symm x = dartAlpha G x := by
      apply (dartAlpha G).injective
      rw [Equiv.apply_symm_apply, dartAlpha_inv]
    rw [hα_inv]
  ext x
  simp only [mem_orbitSet, Finset.mem_image]
  constructor
  · intro hs
    rw [hconj] at hs
    refine ⟨dartAlpha G x, ?_, dartAlpha_inv G x⟩
    have hsc : M.φ⁻¹.SameCycle (dartAlpha G d) (dartAlpha G x) := by
      obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast]
      have hpow : ∀ n : ℕ, (((dartAlpha G).permCongr M.φ⁻¹) ^ n) d =
          dartAlpha G ((M.φ⁻¹ ^ n) (dartAlpha G d)) := by
        intro n; induction n with
        | zero => simp [dartAlpha_inv]
        | succ m ih =>
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, Equiv.permCongr_apply]
          have hsym : (dartAlpha G).symm (dartAlpha G ((M.φ⁻¹ ^ m) (dartAlpha G d))) =
              (M.φ⁻¹ ^ m) (dartAlpha G d) := Equiv.symm_apply_apply _ _
          rw [hsym]
      rw [hpow] at hk
      have := congrArg (dartAlpha G) hk
      simpa [dartAlpha_inv] using this
    exact Perm.sameCycle_inv.mp hsc
  · rintro ⟨y, hy, rfl⟩
    rw [hconj]
    have hy' : M.φ⁻¹.SameCycle (dartAlpha G d) y := Perm.sameCycle_inv.mpr hy
    obtain ⟨k, hk⟩ := hy'.exists_nat_pow_eq
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    have hpow : ∀ n : ℕ, (((dartAlpha G).permCongr M.φ⁻¹) ^ n) d =
        dartAlpha G ((M.φ⁻¹ ^ n) (dartAlpha G d)) := by
      intro n; induction n with
      | zero => simp [dartAlpha_inv]
      | succ m ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, Equiv.permCongr_apply]
        have hsym : (dartAlpha G).symm (dartAlpha G ((M.φ⁻¹ ^ m) (dartAlpha G d))) =
            (M.φ⁻¹ ^ m) (dartAlpha G d) := Equiv.symm_apply_apply _ _
        rw [hsym]
    rw [hpow, hk]

lemma GenusZeroMap.mirror_orbitSet_card (M : GenusZeroMap G) (d : GraphDart G) :
    (orbitSet M.mirror.φ d).card = (orbitSet M.φ (dartAlpha G d)).card := by
  rw [M.mirror_orbitSet_eq, Finset.card_image_of_injective _ (dartAlpha G).injective]

lemma GenusZeroMap.mirror_faceVerts (M : GenusZeroMap G) (d : GraphDart G) :
    (orbitSet M.mirror.φ d).image (fun e => e.1.1) =
      (orbitSet M.φ (dartAlpha G d)).image (fun e => e.1.1) := by
  rw [M.mirror_orbitSet_eq, Finset.image_image]
  ext v
  simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨M.φ x, mem_orbitSet.mpr ((mem_orbitSet.mp hx).trans ⟨1, rfl⟩), ?_⟩
    exact M.φ_fst x
  · rintro ⟨x, hx, rfl⟩
    refine ⟨M.φ⁻¹ x, mem_orbitSet.mpr ((mem_orbitSet.mp hx).trans ⟨-1, rfl⟩), ?_⟩
    have h1 := M.φ_fst (M.φ⁻¹ x)
    have h2 : M.φ (M.φ⁻¹ x) = x := Equiv.apply_symm_apply M.φ x
    rw [h2] at h1
    exact h1.symm

end FaceTriangles

/-! ### Section 2: Master Cycle Unzipping Theorem (`GenusZeroMap.unzipCycle`) -/
section CycleUnzip

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cyclic next index in `Fin L` (`L ≥ 3`). -/
def cycNext {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩

/-- Cyclic previous index in `Fin L` (`L ≥ 3`). -/
def cycPrev {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩

lemma cycNext_val {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    (cycNext hL i).1 = if i.1 + 1 < L then i.1 + 1 else 0 := by
  dsimp only [cycNext]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have := i.2; have : i.1 + 1 = L := by omega
    rw [this, Nat.mod_self]

lemma cycPrev_val {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    (cycPrev hL i).1 = if i.1 = 0 then L - 1 else i.1 - 1 := by
  dsimp only [cycPrev]; have := i.2; split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · have : i.1 + L - 1 = L + (i.1 - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma cycPrev_cycNext {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    cycPrev hL (cycNext hL i) = i := by
  have := i.2; ext; rw [cycPrev_val, cycNext_val]
  by_cases h : i.1 + 1 < L
  · simp [h]
  · simp [h]; omega

lemma cycNext_cycPrev {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    cycNext hL (cycPrev hL i) = i := by
  have := i.2; ext; rw [cycNext_val, cycPrev_val]
  by_cases h : i.1 = 0
  · simp [h]; omega
  · have hlt : i.1 - 1 + 1 < L := by omega
    simp [h, hlt]; omega

lemma cycNext_ne_self {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : cycNext hL i ≠ i := fun h => by
  have hv := congrArg Fin.val h; rw [cycNext_val] at hv
  have := i.2; split_ifs at hv <;> omega

lemma cycNext_ne_cycPrev {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : cycNext hL i ≠ cycPrev hL i := fun h => by
  have hv := congrArg Fin.val h; rw [cycNext_val, cycPrev_val] at hv
  have := i.2; split_ifs at hv <;> omega

/-- The undirected cycle graph on the vertices of `C : List V` (`3 ≤ C.length`, `C.Nodup`). -/
def cycleGraph (C : List V) (hL : 3 ≤ C.length) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i : Fin C.length,
    (u = C.get i ∧ v = C.get (cycNext hL i)) ∨ (u = C.get (cycNext hL i) ∧ v = C.get i)
  symm := ⟨fun _ _ ⟨hne, i, h⟩ => ⟨hne.symm, i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma cycleGraph_adj_iff (C : List V) (hL : 3 ≤ C.length) (hnodup : C.Nodup) (u v : V) :
    (cycleGraph C hL).Adj u v ↔
      ∃ i : Fin C.length,
        (u = C.get i ∧ v = C.get (cycNext hL i)) ∨ (u = C.get (cycNext hL i) ∧ v = C.get i) := by
  constructor
  · exact fun h => h.2
  · rintro ⟨i, h⟩
    refine ⟨?_, i, h⟩
    have hne_v : C.get i ≠ C.get (cycNext hL i) := fun heq =>
      cycNext_ne_self hL i ((List.Nodup.get_inj_iff hnodup).mp heq).symm
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne_v
    · exact hne_v.symm

lemma cycleGraph_card_edges (C : List V) (hL : 3 ≤ C.length) (hnodup : C.Nodup) :
    (cycleGraph C hL).edgeFinset.card = C.length := by
  let f : Fin C.length → Sym2 V := fun i => s(C.get i, C.get (cycNext hL i))
  have hmap : (cycleGraph C hL).edgeFinset = Finset.univ.image f := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
                 cycleGraph_adj_iff C hL hnodup, Finset.mem_image, Finset.mem_univ, true_and,
                 f, Sym2.eq_iff]
      constructor
      · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨i, Or.inl ⟨h1.symm, h2.symm⟩⟩
        · exact ⟨i, Or.inr ⟨h2.symm, h1.symm⟩⟩
  have hinj : Function.Injective f := fun i j hij => by
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact (List.Nodup.get_inj_iff hnodup).mp h1
    · have hi1 : i = cycNext hL j := (List.Nodup.get_inj_iff hnodup).mp h1
      have hi2 : cycNext hL i = j := (List.Nodup.get_inj_iff hnodup).mp h2
      have hsq : cycNext hL (cycNext hL j) = j := by rw [← hi1, hi2]
      have hv := congrArg Fin.val hsq
      rw [cycNext_val, cycNext_val] at hv
      have := j.2
      split_ifs at hv <;> omega
  rw [hmap, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Helper: build `DartMap.SimpleDartCycle` from a vertex simple cycle `C` in `M : GenusZeroMap G`. -/
def GenusZeroMap.toSimpleDartCycle {G : SimpleGraph V} (M : GenusZeroMap G)
    (C : List V) (hL : 3 ≤ C.length) (hnodup : C.Nodup)
    (hadj : ∀ i : Fin C.length, G.Adj (C.get i) (C.get (cycNext hL i))) :
    M.toDartMap.SimpleDartCycle C.length where
  hL := hL
  d i := ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩
  hconn i := by
    apply M.σ_trans
    change C.get (cycNext hL i) = C.get (i + ⟨1, by omega⟩)
    rfl
  hdist i j hs := by
    have hfst := (M.sameCycle_σ_iff _ _).mp hs
    exact (List.Nodup.get_inj_iff hnodup).mp hfst

/-- Packaged output of unzipping a connected `GenusZeroMap G` along a simple cycle `C`. -/
structure UnzipCycleResult {G : SimpleGraph V} (M : GenusZeroMap G)
    (C : List V) (hL : 3 ≤ C.length) (hnodup : C.Nodup)
    (hadj : ∀ i : Fin C.length, G.Adj (C.get i) (C.get (cycNext hL i))) where
  G_int : SimpleGraph V
  M_int : GenusZeroMap G_int
  G_ext : SimpleGraph V
  M_ext : GenusZeroMap G_ext
  isIntDart : GraphDart G → Prop
  -- Subgraph & graph decomposition identities
  hint_le : G_int ≤ G
  hext_le : G_ext ≤ G
  hsup : G_int ⊔ G_ext = G
  hinf : G_int ⊓ G_ext = cycleGraph C hL
  hcyc_int : cycleGraph C hL ≤ G_int
  hcyc_ext : cycleGraph C hL ≤ G_ext
  -- Active vertex partition
  hverts_union : GenusZeroMap.activeVerts G_int ∪ GenusZeroMap.activeVerts G_ext =
    GenusZeroMap.activeVerts G
  hverts_inter : GenusZeroMap.activeVerts G_int ∩ GenusZeroMap.activeVerts G_ext = C.toFinset
  hC_sub_int : C.toFinset ⊆ GenusZeroMap.activeVerts G_int
  hC_sub_ext : C.toFinset ⊆ GenusZeroMap.activeVerts G_ext
  -- Connectedness of both pieces
  hint_conn : ∀ u ∈ GenusZeroMap.activeVerts G_int, ∀ v ∈ GenusZeroMap.activeVerts G_int,
    G_int.Reachable u v
  hext_conn : ∀ u ∈ GenusZeroMap.activeVerts G_ext, ∀ v ∈ GenusZeroMap.activeVerts G_ext,
    G_ext.Reachable u v
  -- Exact edge count identity
  hedge_sum : G_int.edgeFinset.card + G_ext.edgeFinset.card = G.edgeFinset.card + C.length
  -- Discrete Jordan separation
  hsep_int_adj : ∀ u ∈ GenusZeroMap.activeVerts G_int, u ∉ C.toFinset →
    ∀ v : V, G.Adj u v → G_int.Adj u v ∧ ¬ G_ext.Adj u v
  hsep_ext_adj : ∀ u ∈ GenusZeroMap.activeVerts G_ext, u ∉ C.toFinset →
    ∀ v : V, G.Adj u v → G_ext.Adj u v ∧ ¬ G_int.Adj u v
  hsep_no_cross : ∀ u ∈ GenusZeroMap.activeVerts G_int, u ∉ C.toFinset →
    ∀ v ∈ GenusZeroMap.activeVerts G_ext, v ∉ C.toFinset → ¬ G.Adj u v
  -- `isIntDart` characterization
  hisInt_φ : ∀ d : GraphDart G, isIntDart (M.φ d) ↔ isIntDart d
  hisInt_cyc_fwd : ∀ i : Fin C.length,
    isIntDart ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩
  hisInt_cyc_bwd : ∀ i : Fin C.length,
    ¬ isIntDart ⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩
  hisInt_α_off : ∀ d : GraphDart G,
    (∀ i : Fin C.length,
      d.1 ≠ (C.get i, C.get (cycNext hL i)) ∧ d.1 ≠ (C.get (cycNext hL i), C.get i)) →
    (isIntDart (dartAlpha G d) ↔ isIntDart d)
  hG_int_adj_iff : ∀ u v : V, G_int.Adj u v ↔
    (∃ h : G.Adj u v, isIntDart ⟨(u, v), h⟩) ∨
    (∃ i : Fin C.length, u = C.get (cycNext hL i) ∧ v = C.get i)
  hG_ext_adj_iff : ∀ u v : V, G_ext.Adj u v ↔
    (∃ h : G.Adj u v, ¬ isIntDart ⟨(u, v), h⟩) ∨
    (∃ i : Fin C.length, u = C.get i ∧ v = C.get (cycNext hL i))
  -- Exact `φ` action on `M_int` (CW face `C`, old faces preserved)
  hint_φ_cyc : ∀ i : Fin C.length,
    (M_int.φ ⟨(C.get (cycNext hL i), C.get i),
      hcyc_int ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩)⟩).1 =
    (C.get i, C.get (cycPrev hL i))
  hint_φ_old : ∀ d : GraphDart G_int,
    (∀ i : Fin C.length, d.1 ≠ (C.get (cycNext hL i), C.get i)) →
    (M_int.φ d).1 = (M.φ ⟨d.1, hint_le d.2⟩).1 ∧ isIntDart ⟨d.1, hint_le d.2⟩
  hint_orbit_eq : ∀ d : GraphDart G, isIntDart d →
    ∃ d' : GraphDart G_int, d'.1 = d.1 ∧
      (∀ i : Fin C.length, d'.1 ≠ (C.get (cycNext hL i), C.get i)) ∧
      (orbitSet M_int.φ d').image (fun x => x.1) = (orbitSet M.φ d).image (fun x => x.1)
  -- Exact `φ` action on `M_ext` (CCW face `C`, old faces preserved)
  hext_φ_cyc : ∀ i : Fin C.length,
    (M_ext.φ ⟨(C.get i, C.get (cycNext hL i)),
      hcyc_ext ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)⟩).1 =
    (C.get (cycNext hL i), C.get (cycNext hL (cycNext hL i)))
  hext_φ_old : ∀ d : GraphDart G_ext,
    (∀ i : Fin C.length, d.1 ≠ (C.get i, C.get (cycNext hL i))) →
    (M_ext.φ d).1 = (M.φ ⟨d.1, hext_le d.2⟩).1 ∧ ¬ isIntDart ⟨d.1, hext_le d.2⟩
  hext_orbit_eq : ∀ d : GraphDart G, ¬ isIntDart d →
    ∃ d' : GraphDart G_ext, d'.1 = d.1 ∧
      (∀ i : Fin C.length, d'.1 ≠ (C.get i, C.get (cycNext hL i))) ∧
      (orbitSet M_ext.φ d').image (fun x => x.1) = (orbitSet M.φ d).image (fun x => x.1)
  -- CCW sector lemmas at vertices of `C`
  hleft_sector : ∀ (i : Fin C.length) (k : ℕ),
    (∀ t : ℕ, 1 ≤ t → t ≤ k →
      (M.σ ^ t) ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩ ≠
      ⟨(C.get i, C.get (cycPrev hL i)), (G.adj_comm _ _).mp (by
        have h := hadj (cycPrev hL i); rwa [cycNext_cycPrev] at h)⟩) →
    isIntDart ((M.σ ^ k) ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩)
  hright_sector : ∀ (i : Fin C.length) (k : ℕ),
    (∀ t : ℕ, 1 ≤ t → t ≤ k →
      (M.σ ^ t) ⟨(C.get i, C.get (cycPrev hL i)), (G.adj_comm _ _).mp (by
        have h := hadj (cycPrev hL i); rwa [cycNext_cycPrev] at h)⟩ ≠
      ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩) →
    ¬ isIntDart ((M.σ ^ k) ⟨(C.get i, C.get (cycPrev hL i)), (G.adj_comm _ _).mp (by
        have h := hadj (cycPrev hL i); rwa [cycNext_cycPrev] at h)⟩)

section UnzipCycleImpl

variable {G : SimpleGraph V} (M : GenusZeroMap G)
  (C : List V) (hL : 3 ≤ C.length) (hnodup : C.Nodup)
  (hadj : ∀ i : Fin C.length, G.Adj (C.get i) (C.get (cycNext hL i)))

private abbrev uγ := M.toSimpleDartCycle C hL hnodup hadj

private def unzipPInt (z : DartMap.SimpleDartCycle.UnzipDart (GraphDart G) C.length) : Prop :=
  (uγ M C hL hnodup hadj).unzipMap.MapReach
    (DartMap.SimpleDartCycle.uLeft ⟨0, by omega⟩) z

private def unzipEP (z : DartMap.SimpleDartCycle.UnzipDart (GraphDart G) C.length) : V × V :=
  match z with
  | Sum.inl d => d.1
  | Sum.inr (Sum.inl i) => (C.get (cycNext hL i), C.get i)
  | Sum.inr (Sum.inr i) => (C.get i, C.get (cycNext hL i))

private lemma uγ_next_eq (i : Fin C.length) :
    (uγ M C hL hnodup hadj).next i = cycNext hL i := by
  ext; rw [(uγ M C hL hnodup hadj).next_val, cycNext_val]

private lemma uγ_prev_eq (i : Fin C.length) :
    (uγ M C hL hnodup hadj).prev i = cycPrev hL i := by
  ext; rw [(uγ M C hL hnodup hadj).prev_val, cycPrev_val]

private lemma uγ_a_val (i : Fin C.length) :
    ((uγ M C hL hnodup hadj).a i).1 = (C.get i, C.get (cycPrev hL i)) := by
  change (dartAlpha G ((uγ M C hL hnodup hadj).d ((uγ M C hL hnodup hadj).prev i))).1 = _
  rw [uγ_prev_eq]
  change (C.get (cycNext hL (cycPrev hL i)), C.get (cycPrev hL i)) = _
  rw [cycNext_cycPrev]

private lemma uconn_M (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v) :
    ∀ x y : GraphDart G, M.toDartMap.MapReach x y := fun x y => by
  rw [M.toDartMap_mapReach_iff]
  exact hconn x.1.1 (by simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x.1.2, x.2⟩)
    y.1.1 (by simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨y.1.2, y.2⟩)

private lemma unzipPInt_α (z : DartMap.SimpleDartCycle.UnzipDart (GraphDart G) C.length) :
    unzipPInt M C hL hnodup hadj ((uγ M C hL hnodup hadj).unzipMap.α z) ↔
    unzipPInt M C hL hnodup hadj z :=
  ⟨fun h => (uγ M C hL hnodup hadj).unzipMap.mapReach_trans h
      ((uγ M C hL hnodup hadj).unzipMap.mapReach_symm ((uγ M C hL hnodup hadj).unzipMap.mapReach_α z)),
   fun h => (uγ M C hL hnodup hadj).unzipMap.mapReach_trans h ((uγ M C hL hnodup hadj).unzipMap.mapReach_α z)⟩

private lemma unzipPInt_σ (z : DartMap.SimpleDartCycle.UnzipDart (GraphDart G) C.length) :
    unzipPInt M C hL hnodup hadj ((uγ M C hL hnodup hadj).unzipMap.σ z) ↔
    unzipPInt M C hL hnodup hadj z :=
  ⟨fun h => (uγ M C hL hnodup hadj).unzipMap.mapReach_trans h
      ((uγ M C hL hnodup hadj).unzipMap.mapReach_symm ((uγ M C hL hnodup hadj).unzipMap.mapReach_σ z)),
   fun h => (uγ M C hL hnodup hadj).unzipMap.mapReach_trans h ((uγ M C hL hnodup hadj).unzipMap.mapReach_σ z)⟩

private lemma unzipPInt_φ (z : DartMap.SimpleDartCycle.UnzipDart (GraphDart G) C.length) :
    unzipPInt M C hL hnodup hadj ((uγ M C hL hnodup hadj).unzipMap.φ z) ↔
    unzipPInt M C hL hnodup hadj z := by
  let γ := uγ M C hL hnodup hadj
  have h1 : γ.unzipMap.MapReach z (γ.unzipMap.φ z) := by
    have ha := γ.unzipMap.mapReach_α z
    have hs : γ.unzipMap.MapReach (γ.unzipMap.φ z) (γ.unzipMap.α z) := by
      have hσ : γ.unzipMap.σ (γ.unzipMap.φ z) = γ.unzipMap.α z := by
        change γ.unzipMap.σ (γ.unzipMap.σ⁻¹ (γ.unzipMap.α z)) = _
        exact Equiv.apply_symm_apply γ.unzipMap.σ _
      rw [← hσ]; exact γ.unzipMap.mapReach_σ _
    exact γ.unzipMap.mapReach_trans ha (γ.unzipMap.mapReach_symm hs)
  exact ⟨fun h => γ.unzipMap.mapReach_trans h (γ.unzipMap.mapReach_symm h1),
         fun h => γ.unzipMap.mapReach_trans h h1⟩

omit [Fintype V] [DecidableEq V] in
include hadj in
private lemma unzipEP_adj (z : DartMap.SimpleDartCycle.UnzipDart (GraphDart G) C.length) : G.Adj (unzipEP C hL z).1 (unzipEP C hL z).2 := by
  rcases z with d | i | i
  · exact d.2
  · exact (G.adj_comm _ _).mp (hadj i)
  · exact hadj i

private lemma unzipEP_α (z : DartMap.SimpleDartCycle.UnzipDart (GraphDart G) C.length) :
    unzipEP C hL ((uγ M C hL hnodup hadj).unzipMap.α z) = ((unzipEP C hL z).2, (unzipEP C hL z).1) := by
  let γ := uγ M C hL hnodup hadj
  rcases z with d | i | i
  · by_cases hd : ∃ i : Fin C.length, d = γ.d i
    · rcases hd with ⟨i, rfl⟩
      have h1 : γ.unzipMap.α (DartMap.SimpleDartCycle.uOld (γ.d i)) =
          DartMap.SimpleDartCycle.uLeft i := γ.unzipAlpha_d i
      change unzipEP C hL (γ.unzipMap.α (DartMap.SimpleDartCycle.uOld (γ.d i))) = _
      rw [h1]; rfl
    · by_cases ha : ∃ i : Fin C.length, d = γ.a i
      · rcases ha with ⟨i, rfl⟩
        have h1 : γ.unzipMap.α (DartMap.SimpleDartCycle.uOld (γ.a i)) =
            DartMap.SimpleDartCycle.uRight (γ.prev i) := γ.unzipAlpha_αd (γ.prev i)
        change unzipEP C hL (γ.unzipMap.α (DartMap.SimpleDartCycle.uOld (γ.a i))) = _
        rw [h1]
        change (C.get (γ.prev i), C.get (cycNext hL (γ.prev i))) = ((γ.a i).1.2, (γ.a i).1.1)
        rw [uγ_a_val, uγ_prev_eq, cycNext_cycPrev]
      · push Not at hd ha
        have h1 : γ.unzipMap.α (DartMap.SimpleDartCycle.uOld d) =
            DartMap.SimpleDartCycle.uOld (dartAlpha G d) := γ.unzipAlpha_other hd ha
        change unzipEP C hL (γ.unzipMap.α (DartMap.SimpleDartCycle.uOld d)) = _
        rw [h1]; rfl
  · have h1 : γ.unzipMap.α (DartMap.SimpleDartCycle.uLeft i) =
        DartMap.SimpleDartCycle.uOld (γ.d i) := γ.unzipAlpha_l i
    change unzipEP C hL (γ.unzipMap.α (DartMap.SimpleDartCycle.uLeft i)) = _
    rw [h1]; rfl
  · have h1 : γ.unzipMap.α (DartMap.SimpleDartCycle.uRight i) =
        DartMap.SimpleDartCycle.uOld (M.toDartMap.α (γ.d i)) := γ.unzipAlpha_r i
    change unzipEP C hL (γ.unzipMap.α (DartMap.SimpleDartCycle.uRight i)) = _
    rw [h1]; rfl

private lemma unzipEP_σ_fst (z : DartMap.SimpleDartCycle.UnzipDart (GraphDart G) C.length) :
    (unzipEP C hL ((uγ M C hL hnodup hadj).unzipMap.σ z)).1 = (unzipEP C hL z).1 := by
  let γ := uγ M C hL hnodup hadj
  have hrho_fst : ∀ w, (unzipEP C hL (γ.rho w)).1 = (unzipEP C hL w).1 := by
    rintro (x | i | i)
    · by_cases hd : ∃ j : Fin C.length, x = γ.d j
      · rcases hd with ⟨j, rfl⟩
        change (unzipEP C hL (γ.rho (DartMap.SimpleDartCycle.uOld (γ.d j)))).1 = _
        rw [γ.rho_d j]; rfl
      · by_cases ha : ∃ j : Fin C.length, x = γ.a j
        · rcases ha with ⟨j, rfl⟩
          change (unzipEP C hL (γ.rho (DartMap.SimpleDartCycle.uOld (γ.a j)))).1 = _
          rw [γ.rho_a j]
          change C.get (cycNext hL (γ.prev j)) = (γ.a j).1.1
          rw [uγ_prev_eq, cycNext_cycPrev, uγ_a_val]
        · push Not at hd ha
          change (unzipEP C hL (γ.rho (DartMap.SimpleDartCycle.uOld x))).1 = _
          rw [γ.rho_other_old hd ha]; rfl
    · have h1 : γ.rho (DartMap.SimpleDartCycle.uLeft i) =
          DartMap.SimpleDartCycle.uOld (γ.d (γ.next i)) := by
        have := γ.rho_l (γ.next i); rwa [γ.prev_next] at this
      change (unzipEP C hL (γ.rho (DartMap.SimpleDartCycle.uLeft i))).1 = _
      rw [h1]; change C.get (γ.next i) = C.get (cycNext hL i); rw [uγ_next_eq]
    · change (unzipEP C hL (γ.rho (DartMap.SimpleDartCycle.uRight i))).1 = _
      rw [γ.rho_r i]; change (γ.a i).1.1 = C.get i; rw [uγ_a_val]
  change (unzipEP C hL (γ.rho ((M.σ.sumCongr 1) z))).1 = (unzipEP C hL z).1
  rw [hrho_fst]
  rcases z with x | i | i
  · exact M.σ_fst x
  · rfl
  · rfl

private lemma unzipEP_inj_int
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v)
    {z₁ z₂} (h1 : unzipPInt M C hL hnodup hadj z₁) (h2 : unzipPInt M C hL hnodup hadj z₂)
    (heq : unzipEP C hL z₁ = unzipEP C hL z₂) : z₁ = z₂ := by
  let γ := uγ M C hL hnodup hadj
  have hpart := (γ.unzipMap_jordan M.genus_zero (uconn_M M hconn)).2.2.2
  have hP_right : ∀ i : Fin C.length, ¬ unzipPInt M C hL hnodup hadj (DartMap.SimpleDartCycle.uRight i) :=
    fun i => (hpart _).mp (γ.unzipMap_reach_right i).1
  have hP_a : ∀ i : Fin C.length, ¬ unzipPInt M C hL hnodup hadj (DartMap.SimpleDartCycle.uOld (γ.a i)) :=
    fun i => (hpart _).mp (γ.unzipMap_reach_right i).2
  rcases z₁ with d₁ | i₁ | i₁ <;> rcases z₂ with d₂ | i₂ | i₂
  · exact congrArg Sum.inl (Subtype.ext heq)
  · exfalso
    have hd_eq : d₁ = γ.a (γ.next i₂) := by
      apply Subtype.ext; change d₁.1 = (C.get (cycNext hL i₂), C.get i₂) at heq
      rw [heq, uγ_a_val, uγ_next_eq, cycPrev_cycNext]
    rw [hd_eq] at h1; exact hP_a (γ.next i₂) h1
  · exact (hP_right i₂ h2).elim
  · exfalso
    have hd_eq : d₂ = γ.a (γ.next i₁) := by
      apply Subtype.ext; change (C.get (cycNext hL i₁), C.get i₁) = d₂.1 at heq
      rw [← heq, uγ_a_val, uγ_next_eq, cycPrev_cycNext]
    rw [hd_eq] at h2; exact hP_a (γ.next i₁) h2
  · have hi : i₁ = i₂ := (List.Nodup.get_inj_iff hnodup).mp (Prod.mk.inj heq).2
    rw [hi]
  · exact (hP_right i₂ h2).elim
  · exact (hP_right i₁ h1).elim
  · exact (hP_right i₁ h1).elim
  · exact (hP_right i₁ h1).elim

private lemma unzipEP_inj_ext
    {z₁ z₂} (h1 : ¬ unzipPInt M C hL hnodup hadj z₁) (h2 : ¬ unzipPInt M C hL hnodup hadj z₂)
    (heq : unzipEP C hL z₁ = unzipEP C hL z₂) : z₁ = z₂ := by
  let γ := uγ M C hL hnodup hadj
  have hP_left : ∀ i : Fin C.length, unzipPInt M C hL hnodup hadj (DartMap.SimpleDartCycle.uLeft i) :=
    fun i => (γ.unzipMap_reach_left i).1
  have hP_d : ∀ i : Fin C.length, unzipPInt M C hL hnodup hadj (DartMap.SimpleDartCycle.uOld (γ.d i)) :=
    fun i => (γ.unzipMap_reach_left i).2
  rcases z₁ with d₁ | i₁ | i₁ <;> rcases z₂ with d₂ | i₂ | i₂
  · exact congrArg Sum.inl (Subtype.ext heq)
  · exact (h2 (hP_left i₂)).elim
  · exfalso
    have hd_eq : d₁ = γ.d i₂ := Subtype.ext heq
    rw [hd_eq] at h1; exact h1 (hP_d i₂)
  · exact (h1 (hP_left i₁)).elim
  · exact (h1 (hP_left i₁)).elim
  · exact (h1 (hP_left i₁)).elim
  · exfalso
    have hd_eq : d₂ = γ.d i₁ := Subtype.ext heq.symm
    rw [hd_eq] at h2; exact h2 (hP_d i₁)
  · exact (h2 (hP_left i₂)).elim
  · have hi : i₁ = i₂ := (List.Nodup.get_inj_iff hnodup).mp (Prod.mk.inj heq).1
    rw [hi]

private lemma unzipSigma_same_int
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v)
    {z₁ z₂} (h1 : unzipPInt M C hL hnodup hadj z₁) (h2 : unzipPInt M C hL hnodup hadj z₂)
    (hfst : (unzipEP C hL z₁).1 = (unzipEP C hL z₂).1) :
    (uγ M C hL hnodup hadj).unzipMap.σ.SameCycle z₁ z₂ := by
  let γ := uγ M C hL hnodup hadj
  have hpart := (γ.unzipMap_jordan M.genus_zero (uconn_M M hconn)).2.2.2
  have hP_right : ∀ i : Fin C.length, ¬ unzipPInt M C hL hnodup hadj (DartMap.SimpleDartCycle.uRight i) :=
    fun i => (hpart _).mp (γ.unzipMap_reach_right i).1
  by_cases honC : ∃ i : Fin C.length, (unzipEP C hL z₁).1 = C.get i
  · rcases honC with ⟨i, hi⟩
    suffices hall : ∀ z, unzipPInt M C hL hnodup hadj z → (unzipEP C hL z).1 = C.get i →
        γ.unzipMap.σ.SameCycle (DartMap.SimpleDartCycle.uLeft (γ.prev i)) z by
      exact (hall z₁ h1 hi).symm.trans (hall z₂ h2 (hfst.symm.trans hi))
    intro z hz hzfst
    have hL_to_d : γ.unzipMap.σ.SameCycle (DartMap.SimpleDartCycle.uLeft (γ.prev i))
        (DartMap.SimpleDartCycle.uOld (γ.d i)) :=
      ⟨1, by change γ.rho (DartMap.SimpleDartCycle.uLeft (γ.prev i)) = _; exact γ.rho_l i⟩
    rcases z with x | j | j
    · have hs : M.σ.SameCycle (γ.d i) x := M.σ_trans (γ.d i) x hzfst.symm
      let k := Nat.find hs.exists_nat_pow_eq
      have hk_spec : (M.σ ^ k) (γ.d i) = x := Nat.find_spec hs.exists_nat_pow_eq
      have hk_min : ∀ t < k, (M.σ ^ t) (γ.d i) ≠ x := fun t ht => Nat.find_min hs.exists_nat_pow_eq ht
      have hno_a : ∀ t, 1 ≤ t → t ≤ k → (M.σ ^ t) (γ.d i) ≠ γ.a i := by
        intro t ht1 htk hhit
        have hno_d : ∀ s, 1 ≤ s → s ≤ k - t → (M.σ ^ s) (γ.a i) ≠ γ.d i := by
          intro s hs1 hsk hd_hit
          have hper : (M.σ ^ (s + t)) (γ.d i) = γ.d i := by
            rw [pow_add, Perm.mul_apply, hhit, hd_hit]
          have hshort : (M.σ ^ (k - (s + t))) (γ.d i) = x := by
            rw [← hk_spec]
            conv_rhs => rw [show k = (k - (s + t)) + (s + t) by omega, pow_add, Perm.mul_apply, hper]
          exact hk_min (k - (s + t)) (by omega) hshort
        have hrx := γ.unzipMap_right_sector i (k - t) hno_d
        have hx_eq : (M.toDartMap.σ ^ (k - t)) (γ.a i) = x := by
          change (M.σ ^ (k - t)) (γ.a i) = x
          rw [← hhit, ← Perm.mul_apply, ← pow_add, show k - t + t = k by omega, hk_spec]
        rw [hx_eq] at hrx
        exact ((hpart _).mp hrx) hz
      have hno_d' : ∀ t, 1 ≤ t → t < k → (M.σ ^ t) (γ.d i) ≠ γ.d i := by
        intro t ht1 htk hhit
        have hshort : (M.σ ^ (k - t)) (γ.d i) = x := by
          rw [← hk_spec]
          conv_rhs => rw [show k = (k - t) + t by omega, pow_add, Perm.mul_apply, hhit]
        exact hk_min (k - t) (by omega) hshort
      have hstep_walk : ∀ t ≤ k, γ.unzipMap.σ.SameCycle (DartMap.SimpleDartCycle.uOld (γ.d i))
          (DartMap.SimpleDartCycle.uOld ((M.σ ^ t) (γ.d i))) := by
        intro t; induction t with
        | zero => intro _; exact Perm.SameCycle.rfl
        | succ m ihm =>
          intro hm
          refine (ihm (by omega)).trans ⟨1, ?_⟩
          rw [zpow_one]
          have hpow_s : M.σ ((M.σ ^ m) (γ.d i)) = (M.σ ^ (m + 1)) (γ.d i) := by
            rw [pow_succ', Perm.mul_apply]
          change γ.rho (DartMap.SimpleDartCycle.uOld (M.σ ((M.σ ^ m) (γ.d i)))) = _
          rw [hpow_s]
          apply γ.rho_other_old
          · intro j hj
            have hfst_j : (γ.d j).1.1 = C.get i := by
              rw [← hj]; exact ((M.sameCycle_σ_iff (γ.d i) _).mp ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩).symm
            have hij : j = i := (List.Nodup.get_inj_iff hnodup).mp hfst_j
            subst hij
            by_cases hlt : m + 1 < k
            · exact hno_d' (m + 1) (by omega) hlt hj
            · have hmk : m + 1 = k := by omega
              rw [hmk, hk_spec] at hj
              exact hk_min 0 (by omega) (by simpa using hj.symm)
          · intro j hj
            have hfst_j : (γ.a j).1.1 = C.get i := by
              rw [← hj]; exact ((M.sameCycle_σ_iff (γ.d i) _).mp ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩).symm
            rw [uγ_a_val] at hfst_j
            have hij : j = i := (List.Nodup.get_inj_iff hnodup).mp hfst_j
            subst hij
            exact hno_a (m + 1) (by omega) hm hj
      rw [← hk_spec]
      exact hL_to_d.trans (hstep_walk k le_rfl)
    · have hj_eq : cycNext hL j = i := (List.Nodup.get_inj_iff hnodup).mp hzfst
      have hj : j = γ.prev i := by rw [uγ_prev_eq, ← hj_eq, cycPrev_cycNext]
      rw [hj]; exact Perm.SameCycle.rfl
    · exact (hP_right j hz).elim
  · push Not at honC
    rcases z₁ with x₁ | j₁ | j₁
    · rcases z₂ with x₂ | j₂ | j₂
      · obtain ⟨k, rfl⟩ := (M.σ_trans x₁ x₂ hfst).exists_nat_pow_eq
        clear hfst h2
        induction k with
        | zero => exact Perm.SameCycle.rfl
        | succ m ihm =>
          rw [pow_succ', Perm.mul_apply]
          refine ihm.trans ⟨1, ?_⟩
          rw [zpow_one]
          change γ.rho (DartMap.SimpleDartCycle.uOld (M.σ ((M.σ ^ m) x₁))) = _
          apply γ.rho_other_old
          · intro j hj
            have h1' : (M.σ ((M.σ ^ m) x₁)).1.1 = x₁.1.1 := by
              rw [M.σ_fst]; exact ((M.sameCycle_σ_iff x₁ _).mp ⟨(m : ℤ), by rw [zpow_natCast]⟩).symm
            rw [hj] at h1'; exact honC j h1'.symm
          · intro j hj
            have h1' : (M.σ ((M.σ ^ m) x₁)).1.1 = x₁.1.1 := by
              rw [M.σ_fst]; exact ((M.sameCycle_σ_iff x₁ _).mp ⟨(m : ℤ), by rw [zpow_natCast]⟩).symm
            rw [hj, uγ_a_val] at h1'; exact honC j h1'.symm
      · exact (honC (cycNext hL j₂) hfst).elim
      · exact (hP_right j₂ h2).elim
    · exact (honC (cycNext hL j₁) rfl).elim
    · exact (hP_right j₁ h1).elim

private lemma unzipSigma_same_ext
    {z₁ z₂} (h1 : ¬ unzipPInt M C hL hnodup hadj z₁) (h2 : ¬ unzipPInt M C hL hnodup hadj z₂)
    (hfst : (unzipEP C hL z₁).1 = (unzipEP C hL z₂).1) :
    (uγ M C hL hnodup hadj).unzipMap.σ.SameCycle z₁ z₂ := by
  let γ := uγ M C hL hnodup hadj
  have hP_left : ∀ i : Fin C.length, unzipPInt M C hL hnodup hadj (DartMap.SimpleDartCycle.uLeft i) :=
    fun i => (γ.unzipMap_reach_left i).1
  by_cases honC : ∃ i : Fin C.length, (unzipEP C hL z₁).1 = C.get i
  · rcases honC with ⟨i, hi⟩
    suffices hall : ∀ z, ¬ unzipPInt M C hL hnodup hadj z → (unzipEP C hL z).1 = C.get i →
        γ.unzipMap.σ.SameCycle (DartMap.SimpleDartCycle.uRight i) z by
      exact (hall z₁ h1 hi).symm.trans (hall z₂ h2 (hfst.symm.trans hi))
    intro z hz hzfst
    have hR_to_a : γ.unzipMap.σ.SameCycle (DartMap.SimpleDartCycle.uRight i)
        (DartMap.SimpleDartCycle.uOld (γ.a i)) :=
      ⟨1, by change γ.rho (DartMap.SimpleDartCycle.uRight i) = _; exact γ.rho_r i⟩
    rcases z with x | j | j
    · have hs : M.σ.SameCycle (γ.a i) x := M.σ_trans (γ.a i) x (by rw [uγ_a_val]; exact hzfst.symm)
      let k := Nat.find hs.exists_nat_pow_eq
      have hk_spec : (M.σ ^ k) (γ.a i) = x := Nat.find_spec hs.exists_nat_pow_eq
      have hk_min : ∀ t < k, (M.σ ^ t) (γ.a i) ≠ x := fun t ht => Nat.find_min hs.exists_nat_pow_eq ht
      have hno_d : ∀ t, 1 ≤ t → t ≤ k → (M.σ ^ t) (γ.a i) ≠ γ.d i := by
        intro t ht1 htk hhit
        have hno_a : ∀ s, 1 ≤ s → s ≤ k - t → (M.σ ^ s) (γ.d i) ≠ γ.a i := by
          intro s hs1 hsk ha_hit
          have hper : (M.σ ^ (s + t)) (γ.a i) = γ.a i := by
            rw [pow_add, Perm.mul_apply, hhit, ha_hit]
          have hshort : (M.σ ^ (k - (s + t))) (γ.a i) = x := by
            rw [← hk_spec]
            conv_rhs => rw [show k = (k - (s + t)) + (s + t) by omega, pow_add, Perm.mul_apply, hper]
          exact hk_min (k - (s + t)) (by omega) hshort
        have hlx := γ.unzipMap_left_sector i (k - t) hno_a
        have hx_eq : (M.toDartMap.σ ^ (k - t)) (γ.d i) = x := by
          change (M.σ ^ (k - t)) (γ.d i) = x
          rw [← hhit, ← Perm.mul_apply, ← pow_add, show k - t + t = k by omega, hk_spec]
        rw [hx_eq] at hlx
        exact hz hlx
      have hno_a' : ∀ t, 1 ≤ t → t < k → (M.σ ^ t) (γ.a i) ≠ γ.a i := by
        intro t ht1 htk hhit
        have hshort : (M.σ ^ (k - t)) (γ.a i) = x := by
          rw [← hk_spec]
          conv_rhs => rw [show k = (k - t) + t by omega, pow_add, Perm.mul_apply, hhit]
        exact hk_min (k - t) (by omega) hshort
      have hstep_walk : ∀ t ≤ k, γ.unzipMap.σ.SameCycle (DartMap.SimpleDartCycle.uOld (γ.a i))
          (DartMap.SimpleDartCycle.uOld ((M.σ ^ t) (γ.a i))) := by
        intro t; induction t with
        | zero => intro _; exact Perm.SameCycle.rfl
        | succ m ihm =>
          intro hm
          refine (ihm (by omega)).trans ⟨1, ?_⟩
          rw [zpow_one]
          have hpow_s : M.σ ((M.σ ^ m) (γ.a i)) = (M.σ ^ (m + 1)) (γ.a i) := by
            rw [pow_succ', Perm.mul_apply]
          change γ.rho (DartMap.SimpleDartCycle.uOld (M.σ ((M.σ ^ m) (γ.a i)))) = _
          rw [hpow_s]
          apply γ.rho_other_old
          · intro j hj
            have hfst_j : (γ.d j).1.1 = C.get i := by
              rw [← hj]
              have h0 := ((M.sameCycle_σ_iff (γ.a i) _).mp ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩).symm
              rw [uγ_a_val] at h0; exact h0
            have hij : j = i := (List.Nodup.get_inj_iff hnodup).mp hfst_j
            subst hij
            exact hno_d (m + 1) (by omega) hm hj
          · intro j hj
            have hfst_j : (γ.a j).1.1 = C.get i := by
              rw [← hj]
              have h0 := ((M.sameCycle_σ_iff (γ.a i) _).mp ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩).symm
              rw [uγ_a_val] at h0; exact h0
            rw [uγ_a_val] at hfst_j
            have hij : j = i := (List.Nodup.get_inj_iff hnodup).mp hfst_j
            subst hij
            by_cases hlt : m + 1 < k
            · exact hno_a' (m + 1) (by omega) hlt hj
            · have hmk : m + 1 = k := by omega
              rw [hmk, hk_spec] at hj
              exact hk_min 0 (by omega) (by simpa using hj.symm)
      rw [← hk_spec]
      exact hR_to_a.trans (hstep_walk k le_rfl)
    · exact (hz (hP_left j)).elim
    · have hj : j = i := (List.Nodup.get_inj_iff hnodup).mp hzfst
      rw [hj]; exact Perm.SameCycle.rfl
  · push Not at honC
    rcases z₁ with x₁ | j₁ | j₁
    · rcases z₂ with x₂ | j₂ | j₂
      · obtain ⟨k, rfl⟩ := (M.σ_trans x₁ x₂ hfst).exists_nat_pow_eq
        clear hfst h2
        induction k with
        | zero => exact Perm.SameCycle.rfl
        | succ m ihm =>
          rw [pow_succ', Perm.mul_apply]
          refine ihm.trans ⟨1, ?_⟩
          rw [zpow_one]
          change γ.rho (DartMap.SimpleDartCycle.uOld (M.σ ((M.σ ^ m) x₁))) = _
          apply γ.rho_other_old
          · intro j hj
            have h1' : (M.σ ((M.σ ^ m) x₁)).1.1 = x₁.1.1 := by
              rw [M.σ_fst]; exact ((M.sameCycle_σ_iff x₁ _).mp ⟨(m : ℤ), by rw [zpow_natCast]⟩).symm
            rw [hj] at h1'; exact honC j h1'.symm
          · intro j hj
            have h1' : (M.σ ((M.σ ^ m) x₁)).1.1 = x₁.1.1 := by
              rw [M.σ_fst]; exact ((M.sameCycle_σ_iff x₁ _).mp ⟨(m : ℤ), by rw [zpow_natCast]⟩).symm
            rw [hj, uγ_a_val] at h1'; exact honC j h1'.symm
      · exact (h2 (hP_left j₂)).elim
      · exact (honC j₂ hfst).elim
    · exact (h1 (hP_left j₁)).elim
    · exact (honC j₁ rfl).elim

private def unzipGInt : SimpleGraph V where
  Adj u v := ∃ z, unzipPInt M C hL hnodup hadj z ∧ unzipEP C hL z = (u, v)
  symm := ⟨fun u v ⟨z, hz, hep⟩ =>
    ⟨(uγ M C hL hnodup hadj).unzipMap.α z, (unzipPInt_α M C hL hnodup hadj z).mpr hz,
     by rw [unzipEP_α, hep]⟩⟩
  loopless := ⟨fun u ⟨z, _, hep⟩ =>
    G.ne_of_adj (unzipEP_adj C hL hadj z) (by rw [hep])⟩

private def unzipGExt : SimpleGraph V where
  Adj u v := ∃ z, ¬ unzipPInt M C hL hnodup hadj z ∧ unzipEP C hL z = (u, v)
  symm := ⟨fun u v ⟨z, hz, hep⟩ =>
    ⟨(uγ M C hL hnodup hadj).unzipMap.α z, mt (unzipPInt_α M C hL hnodup hadj z).mp hz,
     by rw [unzipEP_α, hep]⟩⟩
  loopless := ⟨fun u ⟨z, _, hep⟩ =>
    G.ne_of_adj (unzipEP_adj C hL hadj z) (by rw [hep])⟩

private def unzipEInt
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v) :
    { z // unzipPInt M C hL hnodup hadj z } ≃ GraphDart (unzipGInt M C hL hnodup hadj) where
  toFun := fun x => ⟨unzipEP C hL x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun := fun d => ⟨d.2.choose, d.2.choose_spec.1⟩
  left_inv := fun ⟨z, hz⟩ => by
    apply Subtype.ext
    have hspec := (⟨z, hz, rfl⟩ : ∃ w, unzipPInt M C hL hnodup hadj w ∧ unzipEP C hL w = unzipEP C hL z).choose_spec
    exact unzipEP_inj_int M C hL hnodup hadj hconn hspec.1 hz hspec.2
  right_inv := fun d => by
    apply Subtype.ext; exact d.2.choose_spec.2

private def unzipEExt :
    { z // ¬ unzipPInt M C hL hnodup hadj z } ≃ GraphDart (unzipGExt M C hL hnodup hadj) where
  toFun := fun x => ⟨unzipEP C hL x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun := fun d => ⟨d.2.choose, d.2.choose_spec.1⟩
  left_inv := fun ⟨z, hz⟩ => by
    apply Subtype.ext
    have hspec := (⟨z, hz, rfl⟩ : ∃ w, ¬ unzipPInt M C hL hnodup hadj w ∧ unzipEP C hL w = unzipEP C hL z).choose_spec
    exact unzipEP_inj_ext M C hL hnodup hadj hspec.1 hz hspec.2
  right_inv := fun d => by
    apply Subtype.ext; exact d.2.choose_spec.2

private def unzipMIntRaw :=
  (uγ M C hL hnodup hadj).unzipMap.restrictClosed (unzipPInt M C hL hnodup hadj)
    (unzipPInt_α M C hL hnodup hadj) (unzipPInt_σ M C hL hnodup hadj)

private def unzipMExtRaw :=
  (uγ M C hL hnodup hadj).unzipMap.restrictClosed (fun z => ¬ unzipPInt M C hL hnodup hadj z)
    (fun z => not_congr (unzipPInt_α M C hL hnodup hadj z))
    (fun z => not_congr (unzipPInt_σ M C hL hnodup hadj z))

private def unzipMInt
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v) :
    GenusZeroMap (unzipGInt M C hL hnodup hadj) :=
  let e_int := unzipEInt M C hL hnodup hadj hconn
  let M_raw := unzipMIntRaw M C hL hnodup hadj
  let M_map := M_raw.equivCongr e_int
  { σ := M_map.σ
    σ_fst := fun d => by
      change (unzipEP C hL ((uγ M C hL hnodup hadj).unzipMap.σ (e_int.symm d).1)).1 = d.1.1
      rw [unzipEP_σ_fst]
      exact congrArg (fun x : GraphDart (unzipGInt M C hL hnodup hadj) => x.1.1) (Equiv.apply_symm_apply e_int d)
    σ_trans := fun d₁ d₂ hfst => by
      have h1 : (unzipEP C hL (e_int.symm d₁).1).1 = (unzipEP C hL (e_int.symm d₂).1).1 := by
        have ha := congrArg (fun x : GraphDart (unzipGInt M C hL hnodup hadj) => x.1.1) (Equiv.apply_symm_apply e_int d₁)
        have hb := congrArg (fun x : GraphDart (unzipGInt M C hL hnodup hadj) => x.1.1) (Equiv.apply_symm_apply e_int d₂)
        exact ha.trans (hfst.trans hb.symm)
      have hsc := unzipSigma_same_int M C hL hnodup hadj hconn (e_int.symm d₁).2 (e_int.symm d₂).2 h1
      have hsc_sub : M_raw.σ.SameCycle (e_int.symm d₁) (e_int.symm d₂) := by
        dsimp only [M_raw, unzipMIntRaw, DartMap.restrictClosed]
        exact Perm.sameCycle_subtypePerm.mpr hsc
      obtain ⟨k, hk⟩ := hsc_sub.exists_nat_pow_eq
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast]
      have hpow : ∀ n : ℕ, (M_map.σ ^ n) d₁ = e_int ((M_raw.σ ^ n) (e_int.symm d₁)) := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
          simp [M_map, DartMap.equivCongr]
      rw [hpow, hk, Equiv.apply_symm_apply]
    genus_zero := by
      have hα : M_map.α = dartAlpha (unzipGInt M C hL hnodup hadj) := by
        apply Equiv.Perm.ext; intro d; apply Subtype.ext
        change unzipEP C hL ((uγ M C hL hnodup hadj).unzipMap.α (e_int.symm d).1) = (d.1.2, d.1.1)
        rw [unzipEP_α]
        have h1 : unzipEP C hL (e_int.symm d).1 = d.1 := congrArg Subtype.val (Equiv.apply_symm_apply e_int d)
        rw [h1]
      have htype : ∀ (A B : DartMap (GraphDart (unzipGInt M C hL hnodup hadj))), A.α = B.α → A.σ = B.σ → A = B := by
        rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
      have hmap : toDartMapOfSigma (unzipGInt M C hL hnodup hadj) M_map.σ = M_map :=
        htype _ M_map hα.symm rfl
      rw [hmap]
      have hG0_U := ((uγ M C hL hnodup hadj).unzipMap_jordan M.genus_zero (uconn_M M hconn)).2.2.1
      have hG0_raw := ((uγ M C hL hnodup hadj).unzipMap.restrictClosed_split
        (unzipPInt M C hL hnodup hadj) (unzipPInt_α M C hL hnodup hadj) (unzipPInt_σ M C hL hnodup hadj)).2.2.2.2 hG0_U
      exact (DartMap.equivCongr_isGenusZero e_int M_raw).mpr hG0_raw.1 }

private def unzipMExt
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v) :
    GenusZeroMap (unzipGExt M C hL hnodup hadj) :=
  let e_ext := unzipEExt M C hL hnodup hadj
  let M_raw := unzipMExtRaw M C hL hnodup hadj
  let M_map := M_raw.equivCongr e_ext
  { σ := M_map.σ
    σ_fst := fun d => by
      change (unzipEP C hL ((uγ M C hL hnodup hadj).unzipMap.σ (e_ext.symm d).1)).1 = d.1.1
      rw [unzipEP_σ_fst]
      exact congrArg (fun x : GraphDart (unzipGExt M C hL hnodup hadj) => x.1.1) (Equiv.apply_symm_apply e_ext d)
    σ_trans := fun d₁ d₂ hfst => by
      have h1 : (unzipEP C hL (e_ext.symm d₁).1).1 = (unzipEP C hL (e_ext.symm d₂).1).1 := by
        have ha := congrArg (fun x : GraphDart (unzipGExt M C hL hnodup hadj) => x.1.1) (Equiv.apply_symm_apply e_ext d₁)
        have hb := congrArg (fun x : GraphDart (unzipGExt M C hL hnodup hadj) => x.1.1) (Equiv.apply_symm_apply e_ext d₂)
        exact ha.trans (hfst.trans hb.symm)
      have hsc := unzipSigma_same_ext M C hL hnodup hadj (e_ext.symm d₁).2 (e_ext.symm d₂).2 h1
      have hsc_sub : M_raw.σ.SameCycle (e_ext.symm d₁) (e_ext.symm d₂) := by
        dsimp only [M_raw, unzipMExtRaw, DartMap.restrictClosed]
        exact Perm.sameCycle_subtypePerm.mpr hsc
      obtain ⟨k, hk⟩ := hsc_sub.exists_nat_pow_eq
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast]
      have hpow : ∀ n : ℕ, (M_map.σ ^ n) d₁ = e_ext ((M_raw.σ ^ n) (e_ext.symm d₁)) := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
          simp [M_map, DartMap.equivCongr]
      rw [hpow, hk, Equiv.apply_symm_apply]
    genus_zero := by
      have hα : M_map.α = dartAlpha (unzipGExt M C hL hnodup hadj) := by
        apply Equiv.Perm.ext; intro d; apply Subtype.ext
        change unzipEP C hL ((uγ M C hL hnodup hadj).unzipMap.α (e_ext.symm d).1) = (d.1.2, d.1.1)
        rw [unzipEP_α]
        have h1 : unzipEP C hL (e_ext.symm d).1 = d.1 := congrArg Subtype.val (Equiv.apply_symm_apply e_ext d)
        rw [h1]
      have htype : ∀ (A B : DartMap (GraphDart (unzipGExt M C hL hnodup hadj))), A.α = B.α → A.σ = B.σ → A = B := by
        rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
      have hmap : toDartMapOfSigma (unzipGExt M C hL hnodup hadj) M_map.σ = M_map :=
        htype _ M_map hα.symm rfl
      rw [hmap]
      have hG0_U := ((uγ M C hL hnodup hadj).unzipMap_jordan M.genus_zero (uconn_M M hconn)).2.2.1
      have hG0_raw := ((uγ M C hL hnodup hadj).unzipMap.restrictClosed_split
        (unzipPInt M C hL hnodup hadj) (unzipPInt_α M C hL hnodup hadj) (unzipPInt_σ M C hL hnodup hadj)).2.2.2.2 hG0_U
      exact (DartMap.equivCongr_isGenusZero e_ext M_raw).mpr hG0_raw.2 }

private lemma unzipMInt_toDart
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v) :
    (unzipMInt M C hL hnodup hadj hconn).toDartMap =
    (unzipMIntRaw M C hL hnodup hadj).equivCongr (unzipEInt M C hL hnodup hadj hconn) := by
  have hα : ((unzipMIntRaw M C hL hnodup hadj).equivCongr (unzipEInt M C hL hnodup hadj hconn)).α =
      dartAlpha (unzipGInt M C hL hnodup hadj) := by
    apply Equiv.Perm.ext; intro d; apply Subtype.ext
    change unzipEP C hL ((uγ M C hL hnodup hadj).unzipMap.α ((unzipEInt M C hL hnodup hadj hconn).symm d).1) = (d.1.2, d.1.1)
    rw [unzipEP_α]
    have h1 : unzipEP C hL ((unzipEInt M C hL hnodup hadj hconn).symm d).1 = d.1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (unzipEInt M C hL hnodup hadj hconn) d)
    rw [h1]
  have htype : ∀ (A B : DartMap (GraphDart (unzipGInt M C hL hnodup hadj))), A.α = B.α → A.σ = B.σ → A = B := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
  exact htype _ _ hα.symm rfl

private lemma unzipMExt_toDart
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v) :
    (unzipMExt M C hL hnodup hadj hconn).toDartMap =
    (unzipMExtRaw M C hL hnodup hadj).equivCongr (unzipEExt M C hL hnodup hadj) := by
  have hα : ((unzipMExtRaw M C hL hnodup hadj).equivCongr (unzipEExt M C hL hnodup hadj)).α =
      dartAlpha (unzipGExt M C hL hnodup hadj) := by
    apply Equiv.Perm.ext; intro d; apply Subtype.ext
    change unzipEP C hL ((uγ M C hL hnodup hadj).unzipMap.α ((unzipEExt M C hL hnodup hadj).symm d).1) = (d.1.2, d.1.1)
    rw [unzipEP_α]
    have h1 : unzipEP C hL ((unzipEExt M C hL hnodup hadj).symm d).1 = d.1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (unzipEExt M C hL hnodup hadj) d)
    rw [h1]
  have htype : ∀ (A B : DartMap (GraphDart (unzipGExt M C hL hnodup hadj))), A.α = B.α → A.σ = B.σ → A = B := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
  exact htype _ _ hα.symm rfl

private lemma unzipMInt_φ
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v)
    (x : { z // unzipPInt M C hL hnodup hadj z }) :
    (unzipMInt M C hL hnodup hadj hconn).φ (unzipEInt M C hL hnodup hadj hconn x) =
    unzipEInt M C hL hnodup hadj hconn
      ⟨(uγ M C hL hnodup hadj).unzipMap.φ x.1, (unzipPInt_φ M C hL hnodup hadj x.1).mpr x.2⟩ := by
  have h1 : (unzipMInt M C hL hnodup hadj hconn).φ =
      (unzipEInt M C hL hnodup hadj hconn).permCongr (unzipMIntRaw M C hL hnodup hadj).φ := by
    change (unzipMInt M C hL hnodup hadj hconn).toDartMap.φ = _
    rw [unzipMInt_toDart, DartMap.equivCongr_φ]
  rw [h1, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  apply congrArg (unzipEInt M C hL hnodup hadj hconn); apply Subtype.ext
  exact (uγ M C hL hnodup hadj).unzipMap.restrictClosed_φ_val (unzipPInt M C hL hnodup hadj)
    (unzipPInt_α M C hL hnodup hadj) (unzipPInt_σ M C hL hnodup hadj) x

private lemma unzipMExt_φ
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v)
    (x : { z // ¬ unzipPInt M C hL hnodup hadj z }) :
    (unzipMExt M C hL hnodup hadj hconn).φ (unzipEExt M C hL hnodup hadj x) =
    unzipEExt M C hL hnodup hadj
      ⟨(uγ M C hL hnodup hadj).unzipMap.φ x.1, mt (unzipPInt_φ M C hL hnodup hadj x.1).mp x.2⟩ := by
  have h1 : (unzipMExt M C hL hnodup hadj hconn).φ =
      (unzipEExt M C hL hnodup hadj).permCongr (unzipMExtRaw M C hL hnodup hadj).φ := by
    change (unzipMExt M C hL hnodup hadj hconn).toDartMap.φ = _
    rw [unzipMExt_toDart, DartMap.equivCongr_φ]
  rw [h1, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  apply congrArg (unzipEExt M C hL hnodup hadj); apply Subtype.ext
  exact (uγ M C hL hnodup hadj).unzipMap.restrictClosed_φ_val
    (fun z => ¬ unzipPInt M C hL hnodup hadj z)
    (fun z => not_congr (unzipPInt_α M C hL hnodup hadj z))
    (fun z => not_congr (unzipPInt_σ M C hL hnodup hadj z)) x

end UnzipCycleImpl

/-- **Master Cycle Unzipping Theorem**:
Every connected `GenusZeroMap G` unzips along any simple cycle `C` (`3 ≤ C.length`, `C.Nodup`)
into two connected genus-0 maps `(G_int, M_int)` and `(G_ext, M_ext)` satisfying the Discrete
Jordan Curve Theorem and exact face/edge/vertex decompositions! -/
def GenusZeroMap.unzipCycle {G : SimpleGraph V} (M : GenusZeroMap G)
    (hconn : ∀ u ∈ GenusZeroMap.activeVerts G, ∀ v ∈ GenusZeroMap.activeVerts G, G.Reachable u v)
    (C : List V) (hL : 3 ≤ C.length) (hnodup : C.Nodup)
    (hadj : ∀ i : Fin C.length, G.Adj (C.get i) (C.get (cycNext hL i))) :
    UnzipCycleResult M C hL hnodup hadj := by
  let L := C.length
  let γ := uγ M C hL hnodup hadj
  let P_int := unzipPInt M C hL hnodup hadj
  let ep := unzipEP (G := G) C hL
  let G_int := unzipGInt M C hL hnodup hadj
  let G_ext := unzipGExt M C hL hnodup hadj
  let e_int := unzipEInt M C hL hnodup hadj hconn
  let e_ext := unzipEExt M C hL hnodup hadj
  let M_int := unzipMInt M C hL hnodup hadj hconn
  let M_ext := unzipMExt M C hL hnodup hadj hconn
  let isIntDart : GraphDart G → Prop := fun d => P_int (DartMap.SimpleDartCycle.uOld d)
  have hpart_U := (γ.unzipMap_jordan M.genus_zero (uconn_M M hconn)).2.2.2
  have hP_left : ∀ i : Fin L, P_int (DartMap.SimpleDartCycle.uLeft i) := fun i => (γ.unzipMap_reach_left i).1
  have hP_d : ∀ i : Fin L, P_int (DartMap.SimpleDartCycle.uOld (γ.d i)) := fun i => (γ.unzipMap_reach_left i).2
  have hP_right : ∀ i : Fin L, ¬ P_int (DartMap.SimpleDartCycle.uRight i) := fun i => (hpart_U _).mp (γ.unzipMap_reach_right i).1
  have hP_a : ∀ i : Fin L, ¬ P_int (DartMap.SimpleDartCycle.uOld (γ.a i)) := fun i => (hpart_U _).mp (γ.unzipMap_reach_right i).2
  have hint_le : G_int ≤ G := fun u v ⟨z, _, hep⟩ => by
    have := unzipEP_adj C hL hadj z; rwa [hep] at this
  have hext_le : G_ext ≤ G := fun u v ⟨z, _, hep⟩ => by
    have := unzipEP_adj C hL hadj z; rwa [hep] at this
  have hG_int_adj_iff : ∀ u v : V, G_int.Adj u v ↔
      (∃ h : G.Adj u v, isIntDart ⟨(u, v), h⟩) ∨
      (∃ i : Fin L, u = C.get (cycNext hL i) ∧ v = C.get i) := by
    intro u v; constructor
    · rintro ⟨z, hz, hep⟩
      rcases z with d | i | i
      · rcases d with ⟨⟨a, b⟩, hab⟩; change (a, b) = (u, v) at hep
        rcases Prod.mk.inj hep with ⟨rfl, rfl⟩; left; exact ⟨hab, hz⟩
      · right; exact ⟨i, (Prod.mk.inj hep).1.symm, (Prod.mk.inj hep).2.symm⟩
      · exact (hP_right i hz).elim
    · rintro (⟨h, hint⟩ | ⟨i, rfl, rfl⟩)
      · exact ⟨DartMap.SimpleDartCycle.uOld ⟨(u, v), h⟩, hint, rfl⟩
      · exact ⟨DartMap.SimpleDartCycle.uLeft i, hP_left i, rfl⟩
  have hG_ext_adj_iff : ∀ u v : V, G_ext.Adj u v ↔
      (∃ h : G.Adj u v, ¬ isIntDart ⟨(u, v), h⟩) ∨
      (∃ i : Fin L, u = C.get i ∧ v = C.get (cycNext hL i)) := by
    intro u v; constructor
    · rintro ⟨z, hz, hep⟩
      rcases z with d | i | i
      · rcases d with ⟨⟨a, b⟩, hab⟩; change (a, b) = (u, v) at hep
        rcases Prod.mk.inj hep with ⟨rfl, rfl⟩; left; exact ⟨hab, hz⟩
      · exact (hz (hP_left i)).elim
      · right; exact ⟨i, (Prod.mk.inj hep).1.symm, (Prod.mk.inj hep).2.symm⟩
    · rintro (⟨h, hext⟩ | ⟨i, rfl, rfl⟩)
      · exact ⟨DartMap.SimpleDartCycle.uOld ⟨(u, v), h⟩, hext, rfl⟩
      · exact ⟨DartMap.SimpleDartCycle.uRight i, hP_right i, rfl⟩
  have hcyc_int : cycleGraph C hL ≤ G_int := by
    intro u v huv
    rcases (cycleGraph_adj_iff C hL hnodup u v).mp huv with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hG_int_adj_iff _ _).mpr (Or.inl ⟨hadj i, hP_d i⟩)
    · exact (hG_int_adj_iff _ _).mpr (Or.inr ⟨i, rfl, rfl⟩)
  have hcyc_ext : cycleGraph C hL ≤ G_ext := by
    intro u v huv
    rcases (cycleGraph_adj_iff C hL hnodup u v).mp huv with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hG_ext_adj_iff _ _).mpr (Or.inr ⟨i, rfl, rfl⟩)
    · exact (hG_ext_adj_iff _ _).mpr (Or.inl ⟨(G.adj_comm _ _).mp (hadj i), by
        have := hP_a (γ.next i)
        have ha_eq : γ.a (γ.next i) = ⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩ := by
          apply Subtype.ext; rw [uγ_a_val, uγ_next_eq, cycPrev_cycNext]
        rwa [ha_eq] at this⟩)
  have hsup : G_int ⊔ G_ext = G := by
    ext u v; simp only [SimpleGraph.sup_adj]
    constructor
    · rintro (h | h); exact hint_le h; exact hext_le h
    · intro h
      by_cases hi : isIntDart ⟨(u, v), h⟩
      · left; exact (hG_int_adj_iff u v).mpr (Or.inl ⟨h, hi⟩)
      · right; exact (hG_ext_adj_iff u v).mpr (Or.inl ⟨h, hi⟩)
  have hinf : G_int ⊓ G_ext = cycleGraph C hL := by
    ext u v; simp only [SimpleGraph.inf_adj]
    constructor
    · rintro ⟨hi, he⟩
      rw [hG_int_adj_iff] at hi; rw [hG_ext_adj_iff] at he
      rcases hi with ⟨h1, hint⟩ | ⟨i, rfl, rfl⟩
      · rcases he with ⟨h2, hext⟩ | ⟨i, rfl, rfl⟩
        · exact (hext hint).elim
        · exact (cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · exact (cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    · intro h; exact ⟨hcyc_int h, hcyc_ext h⟩
  have hC_sub_int : C.toFinset ⊆ GenusZeroMap.activeVerts G_int := by
    intro v hv; rw [List.mem_toFinset] at hv; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨C.get (cycNext hL i), hcyc_int ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hC_sub_ext : C.toFinset ⊆ GenusZeroMap.activeVerts G_ext := by
    intro v hv; rw [List.mem_toFinset] at hv; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨C.get (cycNext hL i), hcyc_ext ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hverts_union : GenusZeroMap.activeVerts G_int ∪ GenusZeroMap.activeVerts G_ext =
      GenusZeroMap.activeVerts G := by
    ext v; simp only [Finset.mem_union, GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨w, hw⟩ | ⟨w, hw⟩); exact ⟨w, hint_le hw⟩; exact ⟨w, hext_le hw⟩
    · rintro ⟨w, hw⟩
      have : (G_int ⊔ G_ext).Adj v w := by rwa [hsup]
      rcases this with h1 | h2; exact Or.inl ⟨w, h1⟩; exact Or.inr ⟨w, h2⟩
  have hoffC_same_comp : ∀ u : V, u ∉ C.toFinset → ∀ d₁ d₂ : GraphDart G,
      d₁.1.1 = u → d₂.1.1 = u → (isIntDart d₁ ↔ isIntDart d₂) := by
    intro u hu d₁ d₂ h1 h2
    obtain ⟨k, rfl⟩ := (M.σ_trans d₁ d₂ (h1.trans h2.symm)).exists_nat_pow_eq
    clear h2
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      set z := (M.σ ^ m) d₁
      have hz_fst : z.1.1 = u := ((M.sameCycle_σ_iff d₁ z).mp ⟨(m : ℤ), by rw [zpow_natCast]⟩).symm.trans h1
      have hσz_fst : (M.σ z).1.1 = u := (M.σ_fst z).trans hz_fst
      have hstep : γ.unzipMap.σ (DartMap.SimpleDartCycle.uOld z) =
          DartMap.SimpleDartCycle.uOld (M.σ z) := by
        change γ.rho (DartMap.SimpleDartCycle.uOld (M.σ z)) = _
        apply γ.rho_other_old
        · intro i hi; rw [hi] at hσz_fst
          exact hu (List.mem_toFinset.mpr (hσz_fst ▸ List.get_mem C i))
        · intro i hi; rw [hi, uγ_a_val] at hσz_fst
          exact hu (List.mem_toFinset.mpr (hσz_fst ▸ List.get_mem C i))
      have h_eq : P_int (DartMap.SimpleDartCycle.uOld (M.σ z)) ↔ P_int (DartMap.SimpleDartCycle.uOld z) := by
        rw [← hstep]; exact unzipPInt_σ M C hL hnodup hadj _
      exact h_eq.symm
  have hverts_inter : GenusZeroMap.activeVerts G_int ∩ GenusZeroMap.activeVerts G_ext = C.toFinset := by
    ext v; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hvI, hvE⟩
      by_contra hvNotC
      simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hvI hvE
      rcases hvI with ⟨w1, hw1⟩; rcases hvE with ⟨w2, hw2⟩
      have h1 : isIntDart ⟨(v, w1), hint_le hw1⟩ := by
        rcases (hG_int_adj_iff v w1).mp hw1 with ⟨_, hi⟩ | ⟨i, rfl, _⟩
        · exact hi
        · exact (hvNotC (List.mem_toFinset.mpr (List.get_mem C (cycNext hL i)))).elim
      have h2 : ¬ isIntDart ⟨(v, w2), hext_le hw2⟩ := by
        rcases (hG_ext_adj_iff v w2).mp hw2 with ⟨_, he⟩ | ⟨i, rfl, _⟩
        · exact he
        · exact (hvNotC (List.mem_toFinset.mpr (List.get_mem C i))).elim
      exact h2 ((hoffC_same_comp v hvNotC _ _ rfl rfl).mp h1)
    · intro hvC; exact ⟨hC_sub_int hvC, hC_sub_ext hvC⟩
  have hint_conn : ∀ u ∈ GenusZeroMap.activeVerts G_int, ∀ v ∈ GenusZeroMap.activeVerts G_int,
      G_int.Reachable u v := by
    intro u hu v hv
    simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨u', hu'⟩; rcases hv with ⟨v', hv'⟩
    let du : GraphDart G_int := ⟨(u, u'), hu'⟩
    let dv : GraphDart G_int := ⟨(v, v'), hv'⟩
    have hreach_U : γ.unzipMap.MapReach (e_int.symm du).1 (e_int.symm dv).1 :=
      γ.unzipMap.mapReach_trans (γ.unzipMap.mapReach_symm (e_int.symm du).2) (e_int.symm dv).2
    have hreach_raw : (unzipMIntRaw M C hL hnodup hadj).MapReach (e_int.symm du) (e_int.symm dv) :=
      (γ.unzipMap.restrictClosed_mapReach_iff P_int (unzipPInt_α M C hL hnodup hadj) (unzipPInt_σ M C hL hnodup hadj) _ _).mpr hreach_U
    have hreach_map : M_int.toDartMap.MapReach du dv := by
      rw [unzipMInt_toDart]
      have h := (DartMap.equivCongr_mapReach e_int (unzipMIntRaw M C hL hnodup hadj) (e_int.symm du) (e_int.symm dv)).mpr hreach_raw
      simpa using h
    exact (M_int.toDartMap_mapReach_iff du dv).mp hreach_map
  have hext_conn : ∀ u ∈ GenusZeroMap.activeVerts G_ext, ∀ v ∈ GenusZeroMap.activeVerts G_ext,
      G_ext.Reachable u v := by
    intro u hu v hv
    simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨u', hu'⟩; rcases hv with ⟨v', hv'⟩
    let du : GraphDart G_ext := ⟨(u, u'), hu'⟩
    let dv : GraphDart G_ext := ⟨(v, v'), hv'⟩
    have hreach_U : γ.unzipMap.MapReach (e_ext.symm du).1 (e_ext.symm dv).1 :=
      γ.unzipMap.mapReach_trans
        (γ.unzipMap.mapReach_symm ((hpart_U _).mpr (e_ext.symm du).2))
        ((hpart_U _).mpr (e_ext.symm dv).2)
    have hreach_raw : (unzipMExtRaw M C hL hnodup hadj).MapReach (e_ext.symm du) (e_ext.symm dv) :=
      (γ.unzipMap.restrictClosed_mapReach_iff (fun z => ¬ P_int z)
        (fun z => not_congr (unzipPInt_α M C hL hnodup hadj z))
        (fun z => not_congr (unzipPInt_σ M C hL hnodup hadj z)) _ _).mpr hreach_U
    have hreach_map : M_ext.toDartMap.MapReach du dv := by
      rw [unzipMExt_toDart]
      have h := (DartMap.equivCongr_mapReach e_ext (unzipMExtRaw M C hL hnodup hadj) (e_ext.symm du) (e_ext.symm dv)).mpr hreach_raw
      simpa using h
    exact (M_ext.toDartMap_mapReach_iff du dv).mp hreach_map
  have hedge_sum : G_int.edgeFinset.card + G_ext.edgeFinset.card = G.edgeFinset.card + C.length := by
    have hu_eq : G_int.edgeFinset ∪ G_ext.edgeFinset = G.edgeFinset := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        have := congrArg (fun H : SimpleGraph V => H.Adj u v) hsup
        simpa [SimpleGraph.sup_adj] using this
    have hi_eq : G_int.edgeFinset ∩ G_ext.edgeFinset = (cycleGraph C hL).edgeFinset := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_inter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        have := congrArg (fun H : SimpleGraph V => H.Adj u v) hinf
        simpa [SimpleGraph.inf_adj] using this
    have hcard := Finset.card_union_add_card_inter G_int.edgeFinset G_ext.edgeFinset
    rw [hu_eq, hi_eq, cycleGraph_card_edges C hL hnodup] at hcard
    exact hcard.symm
  have hsep_int_adj : ∀ u ∈ GenusZeroMap.activeVerts G_int, u ∉ C.toFinset →
      ∀ v : V, G.Adj u v → G_int.Adj u v ∧ ¬ G_ext.Adj u v := by
    intro u hu huNotC v huv
    have hnotE : u ∉ GenusZeroMap.activeVerts G_ext := fun hE =>
      huNotC (hverts_inter ▸ Finset.mem_inter.mpr ⟨hu, hE⟩)
    have hneE : ¬ G_ext.Adj u v := fun h => hnotE (by
      simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, h⟩)
    have hsup_uv : (G_int ⊔ G_ext).Adj u v := by rwa [hsup]
    rcases hsup_uv with hi | he; exact ⟨hi, hneE⟩; exact (hneE he).elim
  have hsep_ext_adj : ∀ u ∈ GenusZeroMap.activeVerts G_ext, u ∉ C.toFinset →
      ∀ v : V, G.Adj u v → G_ext.Adj u v ∧ ¬ G_int.Adj u v := by
    intro u hu huNotC v huv
    have hnotI : u ∉ GenusZeroMap.activeVerts G_int := fun hI =>
      huNotC (hverts_inter ▸ Finset.mem_inter.mpr ⟨hI, hu⟩)
    have hneI : ¬ G_int.Adj u v := fun h => hnotI (by
      simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, h⟩)
    have hsup_uv : (G_int ⊔ G_ext).Adj u v := by rwa [hsup]
    rcases hsup_uv with hi | he; exact (hneI hi).elim; exact ⟨he, hneI⟩
  have hsep_no_cross : ∀ u ∈ GenusZeroMap.activeVerts G_int, u ∉ C.toFinset →
      ∀ v ∈ GenusZeroMap.activeVerts G_ext, v ∉ C.toFinset → ¬ G.Adj u v := by
    intro u hu huNotC v hv hvNotC huv
    exact (hsep_ext_adj v hv hvNotC u ((G.adj_comm _ _).mp huv)).2
      ((G_int.adj_comm _ _).mp (hsep_int_adj u hu huNotC v huv).1)
  have hisInt_φ : ∀ d : GraphDart G, isIntDart (M.φ d) ↔ isIntDart d := fun d => by
    change P_int (DartMap.SimpleDartCycle.uOld (M.toDartMap.φ d)) ↔ P_int (DartMap.SimpleDartCycle.uOld d)
    rw [← γ.unzipMap_φ_old d]; exact unzipPInt_φ M C hL hnodup hadj _
  have hisInt_cyc_fwd : ∀ i : Fin L, isIntDart ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩ := fun i => hP_d i
  have hisInt_cyc_bwd : ∀ i : Fin L,
      ¬ isIntDart ⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩ := fun i => by
    have := hP_a (γ.next i)
    have ha_eq : γ.a (γ.next i) = ⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩ := by
      apply Subtype.ext; rw [uγ_a_val, uγ_next_eq, cycPrev_cycNext]
    rwa [ha_eq] at this
  have hisInt_α_off : ∀ d : GraphDart G,
      (∀ i : Fin L, d.1 ≠ (C.get i, C.get (cycNext hL i)) ∧ d.1 ≠ (C.get (cycNext hL i), C.get i)) →
      (isIntDart (dartAlpha G d) ↔ isIntDart d) := fun d hoff => by
    have hd : ∀ i : Fin L, d ≠ γ.d i := fun i h => (hoff i).1 (congrArg Subtype.val h)
    have ha : ∀ i : Fin L, d ≠ γ.a i := fun i h =>
      (hoff (cycPrev hL i)).2 (by rw [congrArg Subtype.val h, uγ_a_val, cycNext_cycPrev])
    change P_int (DartMap.SimpleDartCycle.uOld (M.toDartMap.α d)) ↔ P_int (DartMap.SimpleDartCycle.uOld d)
    rw [← γ.unzipAlpha_other hd ha]; exact unzipPInt_α M C hL hnodup hadj _
  have hint_φ_cyc : ∀ i : Fin L,
      (M_int.φ ⟨(C.get (cycNext hL i), C.get i),
        hcyc_int ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩)⟩).1 =
      (C.get i, C.get (cycPrev hL i)) := fun i => by
    have heq : (⟨(C.get (cycNext hL i), C.get i),
        hcyc_int ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩)⟩ : GraphDart G_int) =
        e_int ⟨DartMap.SimpleDartCycle.uLeft i, hP_left i⟩ := Subtype.ext rfl
    rw [heq, unzipMInt_φ]
    change ep (γ.unzipMap.φ (DartMap.SimpleDartCycle.uLeft i)) = _
    rw [γ.unzipMap_φ_left i]
    change (C.get (cycNext hL (γ.prev i)), C.get (γ.prev i)) = _
    rw [uγ_prev_eq, cycNext_cycPrev]
  have hint_φ_old : ∀ d : GraphDart G_int,
      (∀ i : Fin L, d.1 ≠ (C.get (cycNext hL i), C.get i)) →
      (M_int.φ d).1 = (M.φ ⟨d.1, hint_le d.2⟩).1 ∧ isIntDart ⟨d.1, hint_le d.2⟩ := fun d hne => by
    let dG : GraphDart G := ⟨d.1, hint_le d.2⟩
    have hx_old : (e_int.symm d).1 = DartMap.SimpleDartCycle.uOld dG := by
      have hep_d : ep (e_int.symm d).1 = d.1 := congrArg Subtype.val (Equiv.apply_symm_apply e_int d)
      have hp_d : P_int (e_int.symm d).1 := (e_int.symm d).2
      rcases hval : (e_int.symm d).1 with x | i | i
      · rw [hval] at hep_d; exact congrArg Sum.inl (Subtype.ext hep_d)
      · rw [hval] at hep_d; exact (hne i hep_d.symm).elim
      · rw [hval] at hp_d; exact (hP_right i hp_d).elim
    have his : isIntDart dG := by
      have hp_d : P_int (e_int.symm d).1 := (e_int.symm d).2; rw [hx_old] at hp_d; exact hp_d
    have hd_eq : d = e_int ⟨DartMap.SimpleDartCycle.uOld dG, his⟩ := by
      apply e_int.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hx_old
    refine ⟨?_, his⟩
    rw [hd_eq, unzipMInt_φ]
    change ep (γ.unzipMap.φ (DartMap.SimpleDartCycle.uOld dG)) = (M.φ dG).1
    rw [γ.unzipMap_φ_old dG]; rfl
  have hint_orbit_eq : ∀ d : GraphDart G, isIntDart d →
      ∃ d' : GraphDart G_int, d'.1 = d.1 ∧
        (∀ i : Fin L, d'.1 ≠ (C.get (cycNext hL i), C.get i)) ∧
        (orbitSet M_int.φ d').image (fun x => x.1) = (orbitSet M.φ d).image (fun x => x.1) := fun d hd => by
    let d' : GraphDart G_int := e_int ⟨DartMap.SimpleDartCycle.uOld d, hd⟩
    have hd'_ne : ∀ i : Fin L, d'.1 ≠ (C.get (cycNext hL i), C.get i) := fun i h => by
      have hdeq : d = ⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩ := Subtype.ext h
      exact hisInt_cyc_bwd i (hdeq ▸ hd)
    have hpow_mem : ∀ n : ℕ, P_int (DartMap.SimpleDartCycle.uOld ((M.φ ^ n) d)) := by
      intro n; induction n with
      | zero => exact hd
      | succ m ihm => rw [pow_succ', Perm.mul_apply]; exact (hisInt_φ _).mpr ihm
    have hpow : ∀ n : ℕ, (M_int.φ ^ n) d' =
        e_int ⟨DartMap.SimpleDartCycle.uOld ((M.φ ^ n) d), hpow_mem n⟩ := by
      intro n; induction n with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', Perm.mul_apply, ihm, unzipMInt_φ]
        apply congrArg e_int; apply Subtype.ext
        change γ.unzipMap.φ (DartMap.SimpleDartCycle.uOld ((M.φ ^ m) d)) =
          DartMap.SimpleDartCycle.uOld ((M.φ ^ (m + 1)) d)
        rw [γ.unzipMap_φ_old, pow_succ', Perm.mul_apply]; rfl
    refine ⟨d', rfl, hd'_ne, ?_⟩
    ext p; simp only [Finset.mem_image, mem_orbitSet]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
      rw [hpow n]; exact ⟨(M.φ ^ n) d, ⟨(n : ℤ), by rw [zpow_natCast]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
      exact ⟨(M_int.φ ^ n) d', ⟨(n : ℤ), by rw [zpow_natCast]⟩, by rw [hpow n]; rfl⟩
  have hext_φ_cyc : ∀ i : Fin L,
      (M_ext.φ ⟨(C.get i, C.get (cycNext hL i)),
        hcyc_ext ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)⟩).1 =
      (C.get (cycNext hL i), C.get (cycNext hL (cycNext hL i))) := fun i => by
    have heq : (⟨(C.get i, C.get (cycNext hL i)),
        hcyc_ext ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)⟩ : GraphDart G_ext) =
        e_ext ⟨DartMap.SimpleDartCycle.uRight i, hP_right i⟩ := Subtype.ext rfl
    rw [heq, unzipMExt_φ]
    change ep (γ.unzipMap.φ (DartMap.SimpleDartCycle.uRight i)) = _
    rw [γ.unzipMap_φ_right i]
    change (C.get (γ.next i), C.get (cycNext hL (γ.next i))) = _; rw [uγ_next_eq]
  have hext_φ_old : ∀ d : GraphDart G_ext,
      (∀ i : Fin L, d.1 ≠ (C.get i, C.get (cycNext hL i))) →
      (M_ext.φ d).1 = (M.φ ⟨d.1, hext_le d.2⟩).1 ∧ ¬ isIntDart ⟨d.1, hext_le d.2⟩ := fun d hne => by
    let dG : GraphDart G := ⟨d.1, hext_le d.2⟩
    have hx_old : (e_ext.symm d).1 = DartMap.SimpleDartCycle.uOld dG := by
      have hep_d : ep (e_ext.symm d).1 = d.1 := congrArg Subtype.val (Equiv.apply_symm_apply e_ext d)
      have hp_d : ¬ P_int (e_ext.symm d).1 := (e_ext.symm d).2
      rcases hval : (e_ext.symm d).1 with x | i | i
      · rw [hval] at hep_d; exact congrArg Sum.inl (Subtype.ext hep_d)
      · rw [hval] at hp_d; exact (hp_d (hP_left i)).elim
      · rw [hval] at hep_d; exact (hne i hep_d.symm).elim
    have hnot : ¬ isIntDart dG := by
      have hp_d : ¬ P_int (e_ext.symm d).1 := (e_ext.symm d).2; rw [hx_old] at hp_d; exact hp_d
    have hd_eq : d = e_ext ⟨DartMap.SimpleDartCycle.uOld dG, hnot⟩ := by
      apply e_ext.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hx_old
    refine ⟨?_, hnot⟩
    rw [hd_eq, unzipMExt_φ]
    change ep (γ.unzipMap.φ (DartMap.SimpleDartCycle.uOld dG)) = (M.φ dG).1
    rw [γ.unzipMap_φ_old dG]; rfl
  have hext_orbit_eq : ∀ d : GraphDart G, ¬ isIntDart d →
      ∃ d' : GraphDart G_ext, d'.1 = d.1 ∧
        (∀ i : Fin L, d'.1 ≠ (C.get i, C.get (cycNext hL i))) ∧
        (orbitSet M_ext.φ d').image (fun x => x.1) = (orbitSet M.φ d).image (fun x => x.1) := fun d hd => by
    let d' : GraphDart G_ext := e_ext ⟨DartMap.SimpleDartCycle.uOld d, hd⟩
    have hd'_ne : ∀ i : Fin L, d'.1 ≠ (C.get i, C.get (cycNext hL i)) := fun i h => by
      have hdeq : d = ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩ := Subtype.ext h
      exact hd (hdeq ▸ hisInt_cyc_fwd i)
    have hpow_mem : ∀ n : ℕ, ¬ P_int (DartMap.SimpleDartCycle.uOld ((M.φ ^ n) d)) := by
      intro n; induction n with
      | zero => exact hd
      | succ m ihm => rw [pow_succ', Perm.mul_apply]; exact mt (hisInt_φ _).mp ihm
    have hpow : ∀ n : ℕ, (M_ext.φ ^ n) d' =
        e_ext ⟨DartMap.SimpleDartCycle.uOld ((M.φ ^ n) d), hpow_mem n⟩ := by
      intro n; induction n with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', Perm.mul_apply, ihm, unzipMExt_φ]
        apply congrArg e_ext; apply Subtype.ext
        change γ.unzipMap.φ (DartMap.SimpleDartCycle.uOld ((M.φ ^ m) d)) =
          DartMap.SimpleDartCycle.uOld ((M.φ ^ (m + 1)) d)
        rw [γ.unzipMap_φ_old, pow_succ', Perm.mul_apply]; rfl
    refine ⟨d', rfl, hd'_ne, ?_⟩
    ext p; simp only [Finset.mem_image, mem_orbitSet]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
      rw [hpow n]; exact ⟨(M.φ ^ n) d, ⟨(n : ℤ), by rw [zpow_natCast]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
      exact ⟨(M_ext.φ ^ n) d', ⟨(n : ℤ), by rw [zpow_natCast]⟩, by rw [hpow n]; rfl⟩
  have hleft_sector : ∀ (i : Fin L) (k : ℕ),
      (∀ t : ℕ, 1 ≤ t → t ≤ k →
        (M.σ ^ t) ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩ ≠
        ⟨(C.get i, C.get (cycPrev hL i)), (G.adj_comm _ _).mp (by
          have h := hadj (cycPrev hL i); rwa [cycNext_cycPrev] at h)⟩) →
      isIntDart ((M.σ ^ k) ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩) := fun i k hno => by
    have ha_eq : γ.a i = ⟨(C.get i, C.get (cycPrev hL i)), (G.adj_comm _ _).mp (by
        have h := hadj (cycPrev hL i); rwa [cycNext_cycPrev] at h)⟩ := Subtype.ext (uγ_a_val M C hL hnodup hadj i)
    exact γ.unzipMap_left_sector i k (fun t ht1 htk hhit => hno t ht1 htk (ha_eq ▸ hhit))
  have hright_sector : ∀ (i : Fin L) (k : ℕ),
      (∀ t : ℕ, 1 ≤ t → t ≤ k →
        (M.σ ^ t) ⟨(C.get i, C.get (cycPrev hL i)), (G.adj_comm _ _).mp (by
          have h := hadj (cycPrev hL i); rwa [cycNext_cycPrev] at h)⟩ ≠
        ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩) →
      ¬ isIntDart ((M.σ ^ k) ⟨(C.get i, C.get (cycPrev hL i)), (G.adj_comm _ _).mp (by
          have h := hadj (cycPrev hL i); rwa [cycNext_cycPrev] at h)⟩) := fun i k hno => by
    have ha_eq : γ.a i = ⟨(C.get i, C.get (cycPrev hL i)), (G.adj_comm _ _).mp (by
        have h := hadj (cycPrev hL i); rwa [cycNext_cycPrev] at h)⟩ := Subtype.ext (uγ_a_val M C hL hnodup hadj i)
    have hstep := γ.unzipMap_right_sector i k (fun t ht1 htk hhit => hno t ht1 htk (ha_eq ▸ hhit))
    rw [ha_eq] at hstep
    exact (hpart_U _).mp hstep
  exact
    { G_int := G_int
      M_int := M_int
      G_ext := G_ext
      M_ext := M_ext
      isIntDart := isIntDart
      hint_le := hint_le
      hext_le := hext_le
      hsup := hsup
      hinf := hinf
      hcyc_int := hcyc_int
      hcyc_ext := hcyc_ext
      hverts_union := hverts_union
      hverts_inter := hverts_inter
      hC_sub_int := hC_sub_int
      hC_sub_ext := hC_sub_ext
      hint_conn := hint_conn
      hext_conn := hext_conn
      hedge_sum := hedge_sum
      hsep_int_adj := hsep_int_adj
      hsep_ext_adj := hsep_ext_adj
      hsep_no_cross := hsep_no_cross
      hisInt_φ := hisInt_φ
      hisInt_cyc_fwd := hisInt_cyc_fwd
      hisInt_cyc_bwd := hisInt_cyc_bwd
      hisInt_α_off := hisInt_α_off
      hG_int_adj_iff := hG_int_adj_iff
      hG_ext_adj_iff := hG_ext_adj_iff
      hint_φ_cyc := hint_φ_cyc
      hint_φ_old := hint_φ_old
      hint_orbit_eq := hint_orbit_eq
      hext_φ_cyc := hext_φ_cyc
      hext_φ_old := hext_φ_old
      hext_orbit_eq := hext_orbit_eq
      hleft_sector := hleft_sector
      hright_sector := hright_sector }

end CycleUnzip

end

end OuterplanarPartition
