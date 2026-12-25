import OuterplanarPartition.PlanarTriangulation

/-!
# W-Triangulations and Combinatorial Cutting Primitives

This module formalizes `WTriangulation V` (2-connected plane graphs with chordless/simple CCW
outer boundary, all inner faces triangular, and no separating 3-cycles) and proves:
1. `UnzipCycleResult.isIntDart_unique`: uniqueness of the Jordan interior dart predicate.
2. `WTriangulation` basics (`innerFaces`, `innerFaceLeftOf`, `K3_props`, `mirror`,
   `PlanarTriangulation.toWTriangulation`).
3. `WTriangulation.extractInsideCycle`: cutting along any simple CCW cycle sharing an outer edge.
4. `WTriangulation.splitAlongPath`: splitting along any chord or interior simple path between two
   outer vertices into two strictly smaller `WTriangulation`s with exact vertex / edge / inner-face
   decomposition.
5. `WTriangulation.peelOuterVertexFan`: CW neighbor sweep around a chordless outer vertex `v` and
   extraction of the remaining `WTriangulation` `T_1` with `T_1.verts = W.verts.erase v`.
-/

namespace OuterplanarPartition

open Equiv SimpleGraph

noncomputable section

section UnzipUnique

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: if a predicate `Q` on `GraphDart G` is `φ`-invariant, `α`-invariant off `C`, true on
all CCW darts of `C`, and false on all CW darts of `C`, then `Q = res.isIntDart`. -/
theorem UnzipCycleResult.isIntDart_unique
    {G : SimpleGraph V} {M : GenusZeroMap G}
    {C : List V} {hL : 3 ≤ C.length} {hnodup : C.Nodup}
    {hadj : ∀ i : Fin C.length, G.Adj (C.get i) (C.get (cycNext hL i))}
    (res : UnzipCycleResult M C hL hnodup hadj)
    (Q : GraphDart G → Prop)
    (hQ_φ : ∀ d : GraphDart G, Q (M.φ d) ↔ Q d)
    (hQ_α : ∀ d : GraphDart G,
      (∀ i : Fin C.length, d.1 ≠ (C.get i, C.get (cycNext hL i)) ∧
                           d.1 ≠ (C.get (cycNext hL i), C.get i)) →
      (Q (dartAlpha G d) ↔ Q d))
    (hQ_fwd : ∀ i : Fin C.length, Q ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩)
    (hQ_bwd : ∀ i : Fin C.length, ¬ Q ⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩) :
    ∀ d : GraphDart G, Q d ↔ res.isIntDart d := by
  -- Helper: `Q` is preserved by `M.φ⁻¹`
  have hQ_φinv : ∀ d : GraphDart G, Q (M.φ⁻¹ d) ↔ Q d := fun d => by
    have h := hQ_φ (M.φ⁻¹ d)
    rw [Perm.inv_def, Equiv.apply_symm_apply] at h
    exact h.symm
  -- Helper: `M.σ d = dartAlpha G (M.φ⁻¹ d)`
  have hσ_eq : ∀ d : GraphDart G, M.σ d = dartAlpha G (M.φ⁻¹ d) := fun d => by
    apply (dartAlpha G).injective
    rw [dartAlpha_inv]
    apply M.φ.injective
    rw [Perm.inv_def, Equiv.apply_symm_apply]
    change M.σ⁻¹ (dartAlpha G (dartAlpha G (M.σ d))) = d
    rw [dartAlpha_inv, Perm.inv_def]
    exact Equiv.symm_apply_apply M.σ d
  have hQ_σ_int : ∀ d : GraphDart G, res.isIntDart d → res.isIntDart (M.σ d) → (Q (M.σ d) ↔ Q d) := by
    intro d hd hσd
    have hφi_int : res.isIntDart (M.φ⁻¹ d) := by
      have := (res.hisInt_φ (M.φ⁻¹ d)).mp
      rw [Perm.inv_def, Equiv.apply_symm_apply] at this
      exact this hd
    have hoff : ∀ i : Fin C.length,
        (M.φ⁻¹ d).1 ≠ (C.get i, C.get (cycNext hL i)) ∧
        (M.φ⁻¹ d).1 ≠ (C.get (cycNext hL i), C.get i) := by
      intro i
      constructor
      · intro heq
        have hda : (M.σ d).1 = (C.get (cycNext hL i), C.get i) := by
          rw [hσ_eq d]; change ((M.φ⁻¹ d).1.2, (M.φ⁻¹ d).1.1) = _; rw [heq]
        have hdeq : M.σ d = ⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩ := Subtype.ext hda
        exact res.hisInt_cyc_bwd i (hdeq ▸ hσd)
      · intro heq
        have hdeq : M.φ⁻¹ d = ⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩ := Subtype.ext heq
        exact res.hisInt_cyc_bwd i (hdeq ▸ hφi_int)
    rw [hσ_eq d, hQ_α (M.φ⁻¹ d) hoff, hQ_φinv d]
  have hQ_σ_ext : ∀ d : GraphDart G, ¬ res.isIntDart d → ¬ res.isIntDart (M.σ d) → (Q (M.σ d) ↔ Q d) := by
    intro d hd hσd
    have hφi_ext : ¬ res.isIntDart (M.φ⁻¹ d) := fun h => by
      have := (res.hisInt_φ (M.φ⁻¹ d)).mpr h
      rw [Perm.inv_def, Equiv.apply_symm_apply] at this
      exact hd this
    have hoff : ∀ i : Fin C.length,
        (M.φ⁻¹ d).1 ≠ (C.get i, C.get (cycNext hL i)) ∧
        (M.φ⁻¹ d).1 ≠ (C.get (cycNext hL i), C.get i) := by
      intro i
      constructor
      · intro heq
        have hdeq : M.φ⁻¹ d = ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩ := Subtype.ext heq
        exact hφi_ext (hdeq ▸ res.hisInt_cyc_fwd i)
      · intro heq
        have hda : (M.σ d).1 = (C.get i, C.get (cycNext hL i)) := by
          rw [hσ_eq d]; change ((M.φ⁻¹ d).1.2, (M.φ⁻¹ d).1.1) = _; rw [heq]
        have hdeq : M.σ d = ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩ := Subtype.ext hda
        exact hσd (hdeq ▸ res.hisInt_cyc_fwd i)
    rw [hσ_eq d, hQ_α (M.φ⁻¹ d) hoff, hQ_φinv d]
  have hQ_same_src_int : ∀ d₁ d₂ : GraphDart G, d₁.1.1 = d₂.1.1 →
      res.isIntDart d₁ → res.isIntDart d₂ → (Q d₁ ↔ Q d₂) := by
    intro d₁ d₂ hsrc h1 h2
    have hsc : M.σ.SameCycle d₁ d₂ := M.σ_trans d₁ d₂ hsrc
    have huniq_exit : ∀ x y : GraphDart G, x.1.1 = y.1.1 →
        (res.isIntDart x ∧ ¬ res.isIntDart (M.σ x)) →
        (res.isIntDart y ∧ ¬ res.isIntDart (M.σ y)) → x = y := by
      intro x y hxy ⟨hxI, hxN⟩ ⟨hyI, hyN⟩
      have hcw : ∀ z : GraphDart G, res.isIntDart z → ¬ res.isIntDart (M.σ z) →
          ∃ i : Fin C.length, (M.σ z).1 = (C.get (cycNext hL i), C.get i) := by
        intro z hzI hzN
        by_contra hnone; push Not at hnone
        have hφiI : res.isIntDart (M.φ⁻¹ z) := by
          have := (res.hisInt_φ (M.φ⁻¹ z)).mp
          rw [Perm.inv_def, Equiv.apply_symm_apply] at this
          exact this hzI
        have hoff : ∀ i : Fin C.length,
            (M.φ⁻¹ z).1 ≠ (C.get i, C.get (cycNext hL i)) ∧
            (M.φ⁻¹ z).1 ≠ (C.get (cycNext hL i), C.get i) := by
          intro i; constructor
          · intro heq; apply hnone i
            rw [hσ_eq z]; change ((M.φ⁻¹ z).1.2, (M.φ⁻¹ z).1.1) = _; rw [heq]
          · intro heq
            have hdeq : M.φ⁻¹ z = ⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩ := Subtype.ext heq
            exact res.hisInt_cyc_bwd i (hdeq ▸ hφiI)
        have : res.isIntDart (M.σ z) := by
          rw [hσ_eq z, res.hisInt_α_off (M.φ⁻¹ z) hoff]; exact hφiI
        exact hzN this
      obtain ⟨ix, hix⟩ := hcw x hxI hxN
      obtain ⟨iy, hiy⟩ := hcw y hyI hyN
      have hsx : (M.σ x).1.1 = x.1.1 := M.σ_fst x
      have hsy : (M.σ y).1.1 = y.1.1 := M.σ_fst y
      have hget_eq : C.get (cycNext hL ix) = C.get (cycNext hL iy) := by
        have h1' : (M.σ x).1.1 = C.get (cycNext hL ix) := congrArg Prod.fst hix
        have h2' : (M.σ y).1.1 = C.get (cycNext hL iy) := congrArg Prod.fst hiy
        rw [← h1', hsx, hxy, ← hsy, h2']
      have hidx_next : cycNext hL ix = cycNext hL iy :=
        (List.nodup_iff_injective_get.mp hnodup) hget_eq
      have hidx : ix = iy := by
        have := congrArg (cycPrev hL) hidx_next
        rwa [cycPrev_cycNext, cycPrev_cycNext] at this
      subst hidx
      exact M.σ.injective (Subtype.ext (hix.trans hiy.symm))
    -- Now walk forward from `d₁` to `d₂`, or forward from `d₂` to `d₁`!
    classical
    let k := Nat.find hsc.exists_nat_pow_eq
    have hk : (M.σ ^ k) d₁ = d₂ := Nat.find_spec hsc.exists_nat_pow_eq
    let m := Nat.find hsc.symm.exists_nat_pow_eq
    have hm : (M.σ ^ m) d₂ = d₁ := Nat.find_spec hsc.symm.exists_nat_pow_eq
    have hwalk : ∀ (a b : GraphDart G) (n : ℕ), (M.σ ^ n) a = b →
        (∀ t ≤ n, res.isIntDart ((M.σ ^ t) a)) → (Q a ↔ Q b) := by
      intro a b n hn hall
      subst hn
      induction n with
      | zero => simp
      | succ r ihr =>
        have hr := ihr (fun t ht => hall t (Nat.le_succ_of_le ht))
        have hstep := hQ_σ_int ((M.σ ^ r) a) (hall r (Nat.le_succ r))
          (by simpa [pow_succ', Perm.mul_apply] using hall (r + 1) le_rfl)
        rw [pow_succ', Perm.mul_apply]
        exact hr.trans hstep.symm
    by_cases hall1 : ∀ t ≤ k, res.isIntDart ((M.σ ^ t) d₁)
    · exact hwalk d₁ d₂ k hk hall1
    · push Not at hall1
      obtain ⟨t₁, ht1_le, ht1_not⟩ := hall1
      -- Find FIRST `s₁ < k` with `res.isIntDart ((M.σ ^ s₁) d₁)` and `¬ res.isIntDart (M.σ ((M.σ ^ s₁) d₁))`
      have hex1 : ∃ s, s < k ∧ res.isIntDart ((M.σ ^ s) d₁) ∧ ¬ res.isIntDart (M.σ ((M.σ ^ s) d₁)) := by
        have hex_not : ∃ t, ¬ res.isIntDart ((M.σ ^ t) d₁) := ⟨t₁, ht1_not⟩
        let t0 := Nat.find hex_not
        have ht0_not : ¬ res.isIntDart ((M.σ ^ t0) d₁) := Nat.find_spec hex_not
        have ht0_le : t0 ≤ t₁ := Nat.find_min' hex_not ht1_not
        have ht0_pos : 0 < t0 := by
          by_contra h0; push Not at h0
          have : t0 = 0 := by omega
          rw [this] at ht0_not; exact ht0_not h1
        have ht0_lt_k : t0 < k := by
          by_contra hge
          have : t0 = k := by omega
          rw [this, hk] at ht0_not; exact ht0_not h2
        refine ⟨t0 - 1, by omega, ?_, ?_⟩
        · by_contra hprev
          exact Nat.find_min hex_not (show t0 - 1 < t0 by omega) hprev
        · have heq : M.σ ((M.σ ^ (t0 - 1)) d₁) = (M.σ ^ t0) d₁ := by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
          rwa [heq]
      obtain ⟨s₁, hs1_lt, hs1_I, hs1_N⟩ := hex1
      -- Now EVERY `t ≤ m` along `d₂` MUST have `res.isIntDart ((M.σ ^ t) d₂)`!
      suffices hall2 : ∀ t ≤ m, res.isIntDart ((M.σ ^ t) d₂) by
        exact (hwalk d₂ d₁ m hm hall2).symm
      by_contra hnot2; push Not at hnot2
      obtain ⟨t₂, ht2_le, ht2_not⟩ := hnot2
      have hex2 : ∃ s, s < m ∧ res.isIntDart ((M.σ ^ s) d₂) ∧ ¬ res.isIntDart (M.σ ((M.σ ^ s) d₂)) := by
        have hex_not : ∃ t, ¬ res.isIntDart ((M.σ ^ t) d₂) := ⟨t₂, ht2_not⟩
        let t0 := Nat.find hex_not
        have ht0_not : ¬ res.isIntDart ((M.σ ^ t0) d₂) := Nat.find_spec hex_not
        have ht0_le : t0 ≤ t₂ := Nat.find_min' hex_not ht2_not
        have ht0_pos : 0 < t0 := by
          by_contra h0; push Not at h0
          have : t0 = 0 := by omega
          rw [this] at ht0_not; exact ht0_not h2
        have ht0_lt_m : t0 < m := by
          by_contra hge
          have : t0 = m := by omega
          rw [this, hm] at ht0_not; exact ht0_not h1
        refine ⟨t0 - 1, by omega, ?_, ?_⟩
        · by_contra hprev
          exact Nat.find_min hex_not (show t0 - 1 < t0 by omega) hprev
        · have heq : M.σ ((M.σ ^ (t0 - 1)) d₂) = (M.σ ^ t0) d₂ := by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
          rwa [heq]
      obtain ⟨s₂, hs2_lt, hs2_I, hs2_N⟩ := hex2
      have hsrc_pow : ∀ (a : GraphDart G) (n : ℕ), ((M.σ ^ n) a).1.1 = a.1.1 := by
        intro a n; induction n with
        | zero => rfl
        | succ r ihr => rw [pow_succ', Perm.mul_apply, M.σ_fst, ihr]
      have hxeq : (M.σ ^ s₁) d₁ = (M.σ ^ s₂) d₂ :=
        huniq_exit _ _ (by rw [hsrc_pow, hsrc_pow, hsrc]) ⟨hs1_I, hs1_N⟩ ⟨hs2_I, hs2_N⟩
      by_cases hle : s₂ ≤ s₁
      · have hpow_eq : (M.σ ^ (s₁ - s₂)) d₁ = d₂ := by
          apply (M.σ ^ s₂).injective
          change ((M.σ ^ s₂) * (M.σ ^ (s₁ - s₂))) d₁ = (M.σ ^ s₂) d₂
          rw [← pow_add, Nat.add_sub_cancel' hle]; exact hxeq
        exact Nat.find_min hsc.exists_nat_pow_eq (show s₁ - s₂ < k by omega) hpow_eq
      · have hpow_eq : (M.σ ^ (s₂ - s₁)) d₂ = d₁ := by
          apply (M.σ ^ s₁).injective
          change ((M.σ ^ s₁) * (M.σ ^ (s₂ - s₁))) d₂ = (M.σ ^ s₁) d₁
          rw [← pow_add, Nat.add_sub_cancel' (by omega : s₁ ≤ s₂)]; exact hxeq.symm
        exact Nat.find_min hsc.symm.exists_nat_pow_eq (show s₂ - s₁ < m by omega) hpow_eq
  have hQ_same_src_ext : ∀ d₁ d₂ : GraphDart G, d₁.1.1 = d₂.1.1 →
      ¬ res.isIntDart d₁ → ¬ res.isIntDart d₂ → (Q d₁ ↔ Q d₂) := by
    intro d₁ d₂ hsrc h1 h2
    have hsc : M.σ.SameCycle d₁ d₂ := M.σ_trans d₁ d₂ hsrc
    have huniq_exit : ∀ x y : GraphDart G, x.1.1 = y.1.1 →
        (¬ res.isIntDart x ∧ res.isIntDart (M.σ x)) →
        (¬ res.isIntDart y ∧ res.isIntDart (M.σ y)) → x = y := by
      intro x y hxy ⟨hxE, hxI⟩ ⟨hyE, hyI⟩
      have hccw : ∀ z : GraphDart G, ¬ res.isIntDart z → res.isIntDart (M.σ z) →
          ∃ i : Fin C.length, (M.σ z).1 = (C.get i, C.get (cycNext hL i)) := by
        intro z hzE hzI
        by_contra hnone; push Not at hnone
        have hφiE : ¬ res.isIntDart (M.φ⁻¹ z) := fun h => by
          have := (res.hisInt_φ (M.φ⁻¹ z)).mpr h
          rw [Perm.inv_def, Equiv.apply_symm_apply] at this; exact hzE this
        have hoff : ∀ i : Fin C.length,
            (M.φ⁻¹ z).1 ≠ (C.get i, C.get (cycNext hL i)) ∧
            (M.φ⁻¹ z).1 ≠ (C.get (cycNext hL i), C.get i) := by
          intro i; constructor
          · intro heq
            have hdeq : M.φ⁻¹ z = ⟨(C.get i, C.get (cycNext hL i)), hadj i⟩ := Subtype.ext heq
            exact hφiE (hdeq ▸ res.hisInt_cyc_fwd i)
          · intro heq; apply hnone i
            rw [hσ_eq z]; change ((M.φ⁻¹ z).1.2, (M.φ⁻¹ z).1.1) = _; rw [heq]
        have : ¬ res.isIntDart (M.σ z) := by
          rw [hσ_eq z, res.hisInt_α_off (M.φ⁻¹ z) hoff]; exact hφiE
        exact this hzI
      obtain ⟨ix, hix⟩ := hccw x hxE hxI
      obtain ⟨iy, hiy⟩ := hccw y hyE hyI
      have hget_eq : C.get ix = C.get iy := by
        have h1' : (M.σ x).1.1 = C.get ix := congrArg Prod.fst hix
        have h2' : (M.σ y).1.1 = C.get iy := congrArg Prod.fst hiy
        rw [← h1', M.σ_fst, hxy, ← M.σ_fst, h2']
      have hidx : ix = iy := (List.nodup_iff_injective_get.mp hnodup) hget_eq
      subst hidx
      exact M.σ.injective (Subtype.ext (hix.trans hiy.symm))
    classical
    let k := Nat.find hsc.exists_nat_pow_eq
    have hk : (M.σ ^ k) d₁ = d₂ := Nat.find_spec hsc.exists_nat_pow_eq
    let m := Nat.find hsc.symm.exists_nat_pow_eq
    have hm : (M.σ ^ m) d₂ = d₁ := Nat.find_spec hsc.symm.exists_nat_pow_eq
    have hwalk : ∀ (a b : GraphDart G) (n : ℕ), (M.σ ^ n) a = b →
        (∀ t ≤ n, ¬ res.isIntDart ((M.σ ^ t) a)) → (Q a ↔ Q b) := by
      intro a b n hn hall
      subst hn
      induction n with
      | zero => simp
      | succ r ihr =>
        have hr := ihr (fun t ht => hall t (Nat.le_succ_of_le ht))
        have hstep := hQ_σ_ext ((M.σ ^ r) a) (hall r (Nat.le_succ r))
          (by simpa [pow_succ', Perm.mul_apply] using hall (r + 1) le_rfl)
        rw [pow_succ', Perm.mul_apply]
        exact hr.trans hstep.symm
    by_cases hall1 : ∀ t ≤ k, ¬ res.isIntDart ((M.σ ^ t) d₁)
    · exact hwalk d₁ d₂ k hk hall1
    · push Not at hall1
      obtain ⟨t₁, ht1_le, ht1_I⟩ := hall1
      have hex1 : ∃ s, s < k ∧ ¬ res.isIntDart ((M.σ ^ s) d₁) ∧ res.isIntDart (M.σ ((M.σ ^ s) d₁)) := by
        have hex_I : ∃ t, res.isIntDart ((M.σ ^ t) d₁) := ⟨t₁, ht1_I⟩
        let t0 := Nat.find hex_I
        have ht0_I : res.isIntDart ((M.σ ^ t0) d₁) := Nat.find_spec hex_I
        have ht0_le : t0 ≤ t₁ := Nat.find_min' hex_I ht1_I
        have ht0_pos : 0 < t0 := by
          by_contra h0; push Not at h0
          have : t0 = 0 := by omega
          rw [this] at ht0_I; exact h1 ht0_I
        have ht0_lt_k : t0 < k := by
          by_contra hge
          have : t0 = k := by omega
          rw [this, hk] at ht0_I; exact h2 ht0_I
        refine ⟨t0 - 1, by omega, ?_, ?_⟩
        · exact Nat.find_min hex_I (show t0 - 1 < t0 by omega)
        · have heq : M.σ ((M.σ ^ (t0 - 1)) d₁) = (M.σ ^ t0) d₁ := by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
          rwa [heq]
      obtain ⟨s₁, hs1_lt, hs1_E, hs1_I⟩ := hex1
      suffices hall2 : ∀ t ≤ m, ¬ res.isIntDart ((M.σ ^ t) d₂) by
        exact (hwalk d₂ d₁ m hm hall2).symm
      by_contra hnot2; push Not at hnot2
      obtain ⟨t₂, ht2_le, ht2_I⟩ := hnot2
      have hex2 : ∃ s, s < m ∧ ¬ res.isIntDart ((M.σ ^ s) d₂) ∧ res.isIntDart (M.σ ((M.σ ^ s) d₂)) := by
        have hex_I : ∃ t, res.isIntDart ((M.σ ^ t) d₂) := ⟨t₂, ht2_I⟩
        let t0 := Nat.find hex_I
        have ht0_I : res.isIntDart ((M.σ ^ t0) d₂) := Nat.find_spec hex_I
        have ht0_le : t0 ≤ t₂ := Nat.find_min' hex_I ht2_I
        have ht0_pos : 0 < t0 := by
          by_contra h0; push Not at h0
          have : t0 = 0 := by omega
          rw [this] at ht0_I; exact h2 ht0_I
        have ht0_lt_m : t0 < m := by
          by_contra hge
          have : t0 = m := by omega
          rw [this, hm] at ht0_I; exact h1 ht0_I
        refine ⟨t0 - 1, by omega, ?_, ?_⟩
        · exact Nat.find_min hex_I (show t0 - 1 < t0 by omega)
        · have heq : M.σ ((M.σ ^ (t0 - 1)) d₂) = (M.σ ^ t0) d₂ := by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
          rwa [heq]
      obtain ⟨s₂, hs2_lt, hs2_E, hs2_I⟩ := hex2
      have hsrc_pow : ∀ (a : GraphDart G) (n : ℕ), ((M.σ ^ n) a).1.1 = a.1.1 := by
        intro a n; induction n with
        | zero => rfl
        | succ r ihr => rw [pow_succ', Perm.mul_apply, M.σ_fst, ihr]
      have hxeq : (M.σ ^ s₁) d₁ = (M.σ ^ s₂) d₂ :=
        huniq_exit _ _ (by rw [hsrc_pow, hsrc_pow, hsrc]) ⟨hs1_E, hs1_I⟩ ⟨hs2_E, hs2_I⟩
      by_cases hle : s₂ ≤ s₁
      · have hpow_eq : (M.σ ^ (s₁ - s₂)) d₁ = d₂ := by
          apply (M.σ ^ s₂).injective
          change ((M.σ ^ s₂) * (M.σ ^ (s₁ - s₂))) d₁ = (M.σ ^ s₂) d₂
          rw [← pow_add, Nat.add_sub_cancel' hle]; exact hxeq
        exact Nat.find_min hsc.exists_nat_pow_eq (show s₁ - s₂ < k by omega) hpow_eq
      · have hpow_eq : (M.σ ^ (s₂ - s₁)) d₂ = d₁ := by
          apply (M.σ ^ s₁).injective
          change ((M.σ ^ s₁) * (M.σ ^ (s₂ - s₁))) d₂ = (M.σ ^ s₁) d₁
          rw [← pow_add, Nat.add_sub_cancel' (by omega : s₁ ≤ s₂)]; exact hxeq.symm
        exact Nat.find_min hsc.symm.exists_nat_pow_eq (show s₂ - s₁ < m by omega) hpow_eq
  have hInt_Q : ∀ d : GraphDart G, res.isIntDart d → Q d := by
    intro d hd
    have hv_act : d.1.1 ∈ GenusZeroMap.activeVerts res.G_int := by
      classical
      simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d.1.2, (res.hG_int_adj_iff _ _).mpr (Or.inl ⟨d.2, hd⟩)⟩
    have hv0_act : C.get ⟨0, by omega⟩ ∈ GenusZeroMap.activeVerts res.G_int := by
      classical
      simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨C.get (cycNext hL ⟨0, by omega⟩),
        res.hcyc_int ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩)⟩
    obtain ⟨p⟩ := res.hint_conn _ hv0_act _ hv_act
    suffices hwalk : ∀ {u v : V} (q : res.G_int.Walk u v),
        (∃ x : GraphDart G, x.1.1 = u ∧ res.isIntDart x ∧ Q x) →
        ∀ y : GraphDart G, y.1.1 = v → res.isIntDart y → Q y by
      exact hwalk p ⟨⟨(C.get ⟨0, by omega⟩, C.get (cycNext hL ⟨0, by omega⟩)), hadj ⟨0, by omega⟩⟩,
        rfl, res.hisInt_cyc_fwd ⟨0, by omega⟩, hQ_fwd ⟨0, by omega⟩⟩ d rfl hd
    intro u v q
    induction q with
    | nil =>
      rintro ⟨x, hx, hxI, hQx⟩ y hy hyI
      exact (hQ_same_src_int x y (hx.trans hy.symm) hxI hyI).mp hQx
    | @cons a b c hab _ ih =>
      intro hex
      apply ih
      rcases (res.hG_int_adj_iff a b).mp hab with ⟨habG, habI⟩ | ⟨i, rfl, rfl⟩
      · rcases hex with ⟨x, hx, hxI, hQx⟩
        have hQab : Q ⟨(a, b), habG⟩ := (hQ_same_src_int x ⟨(a, b), habG⟩ hx hxI habI).mp hQx
        exact ⟨M.φ ⟨(a, b), habG⟩, M.φ_fst _, (res.hisInt_φ _).mpr habI, (hQ_φ _).mpr hQab⟩
      · exact ⟨⟨(C.get i, C.get (cycNext hL i)), hadj i⟩, rfl, res.hisInt_cyc_fwd i, hQ_fwd i⟩
  have hExt_Q : ∀ d : GraphDart G, ¬ res.isIntDart d → ¬ Q d := by
    intro d hd
    have hv_act : d.1.1 ∈ GenusZeroMap.activeVerts res.G_ext := by
      classical
      simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d.1.2, (res.hG_ext_adj_iff _ _).mpr (Or.inl ⟨d.2, hd⟩)⟩
    have hv0_act : C.get (cycNext hL ⟨0, by omega⟩) ∈ GenusZeroMap.activeVerts res.G_ext := by
      classical
      simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨C.get ⟨0, by omega⟩,
        res.hcyc_ext ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨⟨0, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩
    obtain ⟨p⟩ := res.hext_conn _ hv0_act _ hv_act
    suffices hwalk : ∀ {u v : V} (q : res.G_ext.Walk u v),
        (∃ x : GraphDart G, x.1.1 = u ∧ ¬ res.isIntDart x ∧ ¬ Q x) →
        ∀ y : GraphDart G, y.1.1 = v → ¬ res.isIntDart y → ¬ Q y by
      exact hwalk p ⟨⟨(C.get (cycNext hL ⟨0, by omega⟩), C.get ⟨0, by omega⟩),
          (G.adj_comm _ _).mp (hadj ⟨0, by omega⟩)⟩,
        rfl, res.hisInt_cyc_bwd ⟨0, by omega⟩, hQ_bwd ⟨0, by omega⟩⟩ d rfl hd
    intro u v q
    induction q with
    | nil =>
      rintro ⟨x, hx, hxE, hQx⟩ y hy hyE
      exact mt (hQ_same_src_ext x y (hx.trans hy.symm) hxE hyE).mpr hQx
    | @cons a b c hab _ ih =>
      intro hex
      apply ih
      rcases (res.hG_ext_adj_iff a b).mp hab with ⟨habG, habE⟩ | ⟨i, rfl, rfl⟩
      · rcases hex with ⟨x, hx, hxE, hQx⟩
        have hQab : ¬ Q ⟨(a, b), habG⟩ := mt (hQ_same_src_ext x ⟨(a, b), habG⟩ hx hxE habE).mpr hQx
        exact ⟨M.φ ⟨(a, b), habG⟩, M.φ_fst _, mt (res.hisInt_φ _).mp habE, mt (hQ_φ _).mp hQab⟩
      · exact ⟨⟨(C.get (cycNext hL i), C.get i), (G.adj_comm _ _).mp (hadj i)⟩, rfl,
          res.hisInt_cyc_bwd i, hQ_bwd i⟩
  intro d
  constructor
  · intro hQd; by_contra hE; exact hExt_Q d hE hQd
  · exact hInt_Q d

omit [Fintype V] in
/-- A simple cycle `C` (`C.Nodup`, `3 ≤ C.length`) cannot contain a triangle `{x, y, z}` as a
proper subset of its vertex set. -/
lemma cycleGraph_triangle_eq_toFinset {C : List V} {hL : 3 ≤ C.length} (hnodup : C.Nodup)
    {x y z : V} (hxy : (cycleGraph C hL).Adj x y) (hyz : (cycleGraph C hL).Adj y z)
    (hzx : (cycleGraph C hL).Adj z x) :
    ({x, y, z} : Finset V) = C.toFinset := by
  have hne_xy : x ≠ y := (cycleGraph C hL).ne_of_adj hxy
  have hne_yz : y ≠ z := (cycleGraph C hL).ne_of_adj hyz
  have hne_zx : z ≠ x := (cycleGraph C hL).ne_of_adj hzx
  have hnbrs : ∀ (i : Fin C.length) (w : V), (cycleGraph C hL).Adj (C.get i) w →
      w = C.get (cycNext hL i) ∨ w = C.get (cycPrev hL i) := by
    intro i w hw
    rcases (cycleGraph_adj_iff C hL hnodup _ _).mp hw with ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩
    · have hij : i = j := (List.nodup_iff_injective_get.mp hnodup) hj1
      subst hij; exact Or.inl hj2
    · have hij : i = cycNext hL j := (List.nodup_iff_injective_get.mp hnodup) hj1
      have hjp : j = cycPrev hL i := by rw [hij, cycPrev_cycNext]
      rw [← hjp]; exact Or.inr hj2
  have hx_mem : x ∈ C := by
    rcases (cycleGraph_adj_iff C hL hnodup _ _).mp hxy with ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact List.get_mem _ _
  obtain ⟨ix, rfl⟩ := List.mem_iff_get.mp hx_mem
  have hy_cases := hnbrs ix y hxy
  have hz_cases := hnbrs ix z ((cycleGraph C hL).adj_comm _ _ |>.mp hzx)
  have hpair_adj : (cycleGraph C hL).Adj (C.get (cycNext hL ix)) (C.get (cycPrev hL ix)) := by
    rcases hy_cases with rfl | rfl <;> rcases hz_cases with rfl | rfl
    · exact (hne_yz rfl).elim
    · exact hyz
    · exact ((cycleGraph C hL).adj_comm _ _).mp hyz
    · exact (hne_yz rfl).elim
  have hnp_cases := hnbrs (cycNext hL ix) (C.get (cycPrev hL ix)) hpair_adj
  have hnext_prev : cycPrev hL ix = cycNext hL (cycNext hL ix) := by
    rcases hnp_cases with h | h
    · exact (List.nodup_iff_injective_get.mp hnodup) h
    · rw [cycPrev_cycNext] at h
      have heq := (List.nodup_iff_injective_get.mp hnodup) h
      have hne : cycPrev hL ix ≠ ix := by
        intro h1; have := congrArg (cycNext hL) h1; rw [cycNext_cycPrev] at this
        exact cycNext_ne_self hL ix this.symm
      exact (hne heq).elim
  have hlen3 : C.length = 3 := by
    have hval := congrArg Fin.val hnext_prev
    simp only [cycPrev, cycNext] at hval
    have hi : ix.val < C.length := ix.isLt
    have h1 : (ix.val + C.length - 1) % C.length = if ix.val = 0 then C.length - 1 else ix.val - 1 := by
      split_ifs with h0
      · rw [h0]; simp [Nat.mod_eq_of_lt (show C.length - 1 < C.length by omega)]
      · have : ix.val + C.length - 1 = (ix.val - 1) + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : ((ix.val + 1) % C.length + 1) % C.length =
        if ix.val + 2 < C.length then ix.val + 2 else ix.val + 2 - C.length := by
      by_cases ha : ix.val + 1 < C.length
      · rw [Nat.mod_eq_of_lt ha]
        split_ifs with hb
        · exact Nat.mod_eq_of_lt hb
        · have : ix.val + 1 + 1 = C.length := by omega
          rw [this, Nat.mod_self]; omega
      · have heq : ix.val + 1 = C.length := by omega
        rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        split_ifs <;> omega
    rw [h1, h2] at hval
    split_ifs at hval <;> omega
  have hsub : ({C.get ix, y, z} : Finset V) ⊆ C.toFinset := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr (List.get_mem _ _)
    · rcases hy_cases with rfl | rfl <;> exact List.mem_toFinset.mpr (List.get_mem _ _)
    · rcases hz_cases with rfl | rfl <;> exact List.mem_toFinset.mpr (List.get_mem _ _)
  apply Finset.eq_of_subset_of_card_le hsub
  have hnot_mem : C.get ix ∉ ({y, z} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_xy, hne_zx.symm⟩
  rw [List.toFinset_card_of_nodup hnodup, hlen3,
      Finset.card_insert_of_notMem hnot_mem, Finset.card_pair hne_yz]

end UnzipUnique

/-! ### `WTriangulation` Definition and Basic API -/

section WTriangulationDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple W-triangulation (2-connected plane graph with simple CCW outer cycle
`outerCycle`, all inner faces triangular, and no separating 3-cycles). -/
structure WTriangulation (V : Type*) [Fintype V] [DecidableEq V] where
  verts : Finset V
  G : SimpleGraph V
  hsupp : SupportedOn G verts
  emb : GenusZeroMap G
  hact : GenusZeroMap.activeVerts G = verts
  hconn : ∀ u ∈ verts, ∀ v ∈ verts, G.Reachable u v
  outerCycle : List V
  houter_len : 3 ≤ outerCycle.length
  houter_nodup : outerCycle.Nodup
  houter_adj : ∀ i : Fin outerCycle.length,
    G.Adj (outerCycle.get i) (outerCycle.get (cycNext houter_len i))
  houter_φ : ∀ i : Fin outerCycle.length,
    (emb.φ ⟨(outerCycle.get (cycNext houter_len i), outerCycle.get i),
      (G.adj_comm _ _).mp (houter_adj i)⟩).1 =
    (outerCycle.get i, outerCycle.get (cycPrev houter_len i))
  hinner_tri : ∀ d : GraphDart G,
    (∀ i : Fin outerCycle.length,
      d.1 ≠ (outerCycle.get (cycNext houter_len i), outerCycle.get i)) →
    (orbitSet emb.φ d).card = 3
  hno_sep3 : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj z x →
    ({x, y, z} : Finset V) ≠ outerCycle.toFinset →
    ∃ d : GraphDart G,
      (∀ i : Fin outerCycle.length,
        d.1 ≠ (outerCycle.get (cycNext houter_len i), outerCycle.get i)) ∧
      (orbitSet emb.φ d).image (fun u => u.1.1) = {x, y, z}

namespace WTriangulation

variable (W : WTriangulation V)

/-- Number of undirected edges of `W`. -/
def numEdges : ℕ := by classical exact W.G.edgeFinset.card

/-- The `i`-th CW dart on the outer face of `W`: `(outerCycle[i+1], outerCycle[i])`. -/
def outerDartCW (i : Fin W.outerCycle.length) : GraphDart W.G :=
  ⟨(W.outerCycle.get (cycNext W.houter_len i), W.outerCycle.get i),
    (W.G.adj_comm _ _).mp (W.houter_adj i)⟩

/-- The `i`-th CCW dart on the outer boundary of `W`: `(outerCycle[i], outerCycle[i+1])`. -/
def outerDartCCW (i : Fin W.outerCycle.length) : GraphDart W.G :=
  ⟨(W.outerCycle.get i, W.outerCycle.get (cycNext W.houter_len i)), W.houter_adj i⟩

/-- Canonical outer face dart `outerDartCW 0`. -/
def outerFaceDart : GraphDart W.G :=
  W.outerDartCW ⟨0, by have := W.houter_len; omega⟩

/-- Predicate: `d` is one of the CW darts on `W`'s outer face. -/
def isOuterDart (d : GraphDart W.G) : Prop :=
  ∃ i : Fin W.outerCycle.length, d = W.outerDartCW i

lemma isOuterDart_iff_val (d : GraphDart W.G) :
    W.isOuterDart d ↔
      ∃ i : Fin W.outerCycle.length,
        d.1 = (W.outerCycle.get (cycNext W.houter_len i), W.outerCycle.get i) := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩

lemma hconn_active : ∀ u ∈ GenusZeroMap.activeVerts W.G, ∀ v ∈ GenusZeroMap.activeVerts W.G,
    W.G.Reachable u v := by
  rw [W.hact]; exact W.hconn

lemma outer_φ_step (i : Fin W.outerCycle.length) :
    W.emb.φ (W.outerDartCW i) = W.outerDartCW (cycPrev W.houter_len i) := by
  apply Subtype.ext
  have h := W.houter_φ i
  change (W.emb.φ (W.outerDartCW i)).1 =
    (W.outerCycle.get (cycNext W.houter_len (cycPrev W.houter_len i)),
     W.outerCycle.get (cycPrev W.houter_len i))
  rw [cycNext_cycPrev]
  exact h

lemma outerDartCW_sameCycle (i j : Fin W.outerCycle.length) :
    W.emb.φ.SameCycle (W.outerDartCW i) (W.outerDartCW j) := by
  have hstep : ∀ k : Fin W.outerCycle.length,
      W.emb.φ.SameCycle (W.outerDartCW k) (W.outerDartCW (cycNext W.houter_len k)) := fun k => by
    have h := W.outer_φ_step (cycNext W.houter_len k)
    rw [cycPrev_cycNext] at h
    exact (Perm.SameCycle.symm ⟨1, h⟩)
  have hpow : ∀ (n : ℕ) (k : Fin W.outerCycle.length),
      W.emb.φ.SameCycle (W.outerDartCW k)
        (W.outerDartCW ⟨(k.val + n) % W.outerCycle.length,
          Nat.mod_lt _ (by have := W.houter_len; omega)⟩) := by
    intro n; induction n with
    | zero =>
      intro k
      have heq : (⟨(k.val + 0) % W.outerCycle.length,
          Nat.mod_lt _ (by have := W.houter_len; omega)⟩ : Fin W.outerCycle.length) = k :=
        Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
      rw [heq]
    | succ m ihm =>
      intro k
      refine (ihm k).trans ?_
      have hne : cycNext W.houter_len
          ⟨(k.val + m) % W.outerCycle.length, Nat.mod_lt _ (by have := W.houter_len; omega)⟩ =
          ⟨(k.val + (m + 1)) % W.outerCycle.length, Nat.mod_lt _ (by have := W.houter_len; omega)⟩ := by
        apply Fin.ext; simp only [cycNext]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← hne]
      exact hstep _
  have hlen := W.houter_len
  let d := (j.val + W.outerCycle.length - i.val) % W.outerCycle.length
  have h := hpow d i
  have heq : (⟨(i.val + d) % W.outerCycle.length, Nat.mod_lt _ (by omega)⟩ : Fin W.outerCycle.length) = j := by
    apply Fin.ext
    dsimp only [d]
    rw [Nat.add_mod_mod]
    have h1 : i.val + (j.val + W.outerCycle.length - i.val) = j.val + W.outerCycle.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  rwa [heq] at h

lemma isOuterDart_iff_sameCycle (d : GraphDart W.G) :
    W.isOuterDart d ↔ W.emb.φ.SameCycle W.outerFaceDart d := by
  constructor
  · rintro ⟨i, rfl⟩; exact W.outerDartCW_sameCycle _ i
  · intro hsc
    obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq; clear hsc
    induction k with
    | zero => exact ⟨⟨0, by have := W.houter_len; omega⟩, rfl⟩
    | succ m ihm =>
      rcases ihm with ⟨i, hi⟩
      rw [pow_succ', Perm.mul_apply, hi, W.outer_φ_step i]
      exact ⟨cycPrev W.houter_len i, rfl⟩

lemma isOuterDart_φ (d : GraphDart W.G) : W.isOuterDart (W.emb.φ d) ↔ W.isOuterDart d := by
  rw [W.isOuterDart_iff_sameCycle, W.isOuterDart_iff_sameCycle]
  constructor
  · intro h; exact h.trans (Perm.SameCycle.symm ⟨1, rfl⟩)
  · intro h; exact h.trans ⟨1, rfl⟩

lemma outerCycle_subset_verts : W.outerCycle.toFinset ⊆ W.verts := by
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
  exact (W.hsupp (W.houter_adj i)).1

lemma inner_tri_of_not_outer {d : GraphDart W.G} (h : ¬ W.isOuterDart d) :
    (orbitSet W.emb.φ d).card = 3 :=
  W.hinner_tri d (fun i hi => h ⟨i, Subtype.ext hi⟩)

/-- Inner triangular faces of `W`: all `Tri V` arising from non-outer `φ`-orbits. -/
def innerFaces : Finset (Tri V) := by
  classical
  exact (Finset.univ.filter (fun d : GraphDart W.G => ¬ W.isOuterDart d)).attach.image
    (fun ⟨d, hd⟩ => W.emb.triOfFaceDart d (W.inner_tri_of_not_outer (Finset.mem_filter.mp hd).2))

lemma mem_innerFaces_iff (t : Tri V) :
    t ∈ W.innerFaces ↔
      ∃ (d : GraphDart W.G) (hnd : ¬ W.isOuterDart d),
        W.emb.triOfFaceDart d (W.inner_tri_of_not_outer hnd) = t := by
  classical
  simp only [innerFaces, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ]

lemma innerFace_edges {t : Tri V} (ht : t ∈ W.innerFaces) :
    ∀ u ∈ t.1, ∀ v ∈ t.1, u ≠ v → W.G.Adj u v := by
  rcases (W.mem_innerFaces_iff t).mp ht with ⟨d, hnd, rfl⟩
  have hp := W.emb.triFace_props d (W.inner_tri_of_not_outer hnd)
  rw [W.emb.triOfFaceDart_eq_mkTri]
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (huv rfl).elim
  · exact hp.2.2.2.1
  · exact (W.G.adj_comm _ _).mp hp.2.2.2.2.2.1
  · exact (W.G.adj_comm _ _).mp hp.2.2.2.1
  · exact (huv rfl).elim
  · exact hp.2.2.2.2.1
  · exact hp.2.2.2.2.2.1
  · exact (W.G.adj_comm _ _).mp hp.2.2.2.2.1
  · exact (huv rfl).elim

lemma innerFace_subset_verts {t : Tri V} (ht : t ∈ W.innerFaces) : t.1 ⊆ W.verts := by
  intro u hu
  have hex : ∃ v ∈ t.1, v ≠ u := by
    have hpos : 0 < (t.1.erase u).card := by rw [Finset.card_erase_of_mem hu, t.2]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
  rcases hex with ⟨v, hv, hvu⟩
  exact (W.hsupp (W.innerFace_edges ht u hu v hv hvu.symm)).1

lemma no_sep3_mem_innerFaces {x y z : V} (hxy : W.G.Adj x y) (hyz : W.G.Adj y z) (hzx : W.G.Adj z x)
    (hne_out : ({x, y, z} : Finset V) ≠ W.outerCycle.toFinset) :
    mkTri (W.G.ne_of_adj hxy) (W.G.ne_of_adj hzx).symm (W.G.ne_of_adj hyz) ∈ W.innerFaces := by
  obtain ⟨d, hnot, hverts⟩ := W.hno_sep3 x y z hxy hyz hzx hne_out
  have hnd : ¬ W.isOuterDart d := fun ⟨i, hi⟩ => hnot i (congrArg Subtype.val hi)
  exact (W.mem_innerFaces_iff _).mpr ⟨d, hnd, Subtype.ext hverts⟩

/-- Unique third vertex `w` of the inner triangular face to the LEFT of any non-outer dart `(u, v)`. -/
def innerFaceLeftOf {u v : V} (huv : W.G.Adj u v) (hnd : ¬ W.isOuterDart ⟨(u, v), huv⟩) :
    { w : V //
      u ≠ w ∧ v ≠ w ∧ W.G.Adj v w ∧ W.G.Adj w u ∧
      (W.emb.φ ⟨(u, v), huv⟩).1 = (v, w) ∧
      (W.emb.φ (W.emb.φ ⟨(u, v), huv⟩)).1 = (w, u) ∧
      mkTri (W.G.ne_of_adj huv) (W.G.ne_of_adj (W.emb.triFace_props ⟨(u, v), huv⟩ (W.inner_tri_of_not_outer hnd)).2.2.2.2.2.1).symm
        (W.G.ne_of_adj (W.emb.triFace_props ⟨(u, v), huv⟩ (W.inner_tri_of_not_outer hnd)).2.2.2.2.1) ∈ W.innerFaces } := by
  let d : GraphDart W.G := ⟨(u, v), huv⟩
  have hp := W.emb.triFace_props d (W.inner_tri_of_not_outer hnd)
  refine ⟨(W.emb.φ d).1.2, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, ?_⟩
  rw [W.mem_innerFaces_iff]
  refine ⟨d, hnd, Subtype.ext ?_⟩
  rw [W.emb.triOfFaceDart_eq_mkTri]; rfl

/-- No CCW dart of `W.outerCycle` is a CW outer dart. -/
lemma outerDartCCW_not_outer (i : Fin W.outerCycle.length) :
    ¬ W.isOuterDart (W.outerDartCCW i) := by
  rintro ⟨j, hj⟩
  have h1 : W.outerCycle.get i = W.outerCycle.get (cycNext W.houter_len j) :=
    congrArg (fun d : GraphDart W.G => d.1.1) hj
  have h2 : W.outerCycle.get (cycNext W.houter_len i) = W.outerCycle.get j :=
    congrArg (fun d : GraphDart W.G => d.1.2) hj
  have hij1 : i = cycNext W.houter_len j := (List.nodup_iff_injective_get.mp W.houter_nodup) h1
  have hij2 : cycNext W.houter_len i = j := (List.nodup_iff_injective_get.mp W.houter_nodup) h2
  have hnext2 : cycNext W.houter_len (cycNext W.houter_len j) = j := by rw [← hij1, hij2]
  have hval := congrArg Fin.val hnext2
  simp only [cycNext] at hval
  have hL := W.houter_len
  have hjlt := j.isLt
  by_cases ha : j.val + 1 < W.outerCycle.length
  · rw [Nat.mod_eq_of_lt ha] at hval
    by_cases hb : j.val + 1 + 1 < W.outerCycle.length
    · rw [Nat.mod_eq_of_lt hb] at hval; omega
    · have : j.val + 1 + 1 = W.outerCycle.length := by omega
      rw [this, Nat.mod_self] at hval; omega
  · have : j.val + 1 = W.outerCycle.length := by omega
    rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- If `W.numEdges > 3`, then `W.outerCycle.toFinset` is NOT the vertex set of any inner face of `W`. -/
lemma outerCycle_not_innerFace_of_gt_three (hgt : 3 < W.numEdges) :
    ∀ t ∈ W.innerFaces, t.1 ≠ W.outerCycle.toFinset := by
  intro t ht heq
  have hlen3 : W.outerCycle.length = 3 := by
    have h1 := t.2
    rw [heq, List.toFinset_card_of_nodup W.houter_nodup] at h1
    exact h1
  rcases (W.mem_innerFaces_iff t).mp ht with ⟨d, hnd, rfl⟩
  let i0 : Fin W.outerCycle.length := ⟨0, by omega⟩
  let i1 : Fin W.outerCycle.length := ⟨1, by omega⟩
  let i2 : Fin W.outerCycle.length := ⟨2, by omega⟩
  have hn0 : cycNext W.houter_len i0 = i1 := Fin.ext (by simp [cycNext, i0, i1, hlen3])
  have hn1 : cycNext W.houter_len i1 = i2 := Fin.ext (by simp [cycNext, i1, i2, hlen3])
  have hn2 : cycNext W.houter_len i2 = i0 := Fin.ext (by simp [cycNext, i2, i0, hlen3])
  have hfin_eq : W.outerCycle.toFinset = {W.outerCycle.get i0, W.outerCycle.get i1, W.outerCycle.get i2} := by
    ext v; simp only [List.mem_toFinset, List.mem_iff_get, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [i0, i1, i2]
    · rintro (rfl | rfl | rfl)
      · exact ⟨i0, rfl⟩
      · exact ⟨i1, rfl⟩
      · exact ⟨i2, rfl⟩
  have hsub : orbitSet W.emb.φ d ⊆ {W.outerDartCCW i0, W.outerDartCCW i1, W.outerDartCCW i2} := by
    intro x hx
    have hx_not_out : ¬ W.isOuterDart x := fun ho =>
      hnd ((W.isOuterDart_iff_sameCycle d).mpr ((W.isOuterDart_iff_sameCycle x).mp ho |>.trans (mem_orbitSet.mp hx).symm))
    have hx_tri : (W.emb.triOfFaceDart x (W.inner_tri_of_not_outer hx_not_out)).1 =
        {W.outerCycle.get i0, W.outerCycle.get i1, W.outerCycle.get i2} := by
      rw [W.emb.triOfFaceDart_sameCycle (W.inner_tri_of_not_outer hx_not_out)
          (W.inner_tri_of_not_outer hnd) (mem_orbitSet.mp hx).symm, heq, hfin_eq]
    rw [W.emb.triOfFaceDart_eq_mkTri] at hx_tri
    have hx1 : x.1.1 ∈ ({W.outerCycle.get i0, W.outerCycle.get i1, W.outerCycle.get i2} : Finset V) := hx_tri ▸ by simp
    have hx2 : x.1.2 ∈ ({W.outerCycle.get i0, W.outerCycle.get i1, W.outerCycle.get i2} : Finset V) := hx_tri ▸ by simp
    have hne := W.G.ne_of_adj x.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with h1 | h1 | h1 <;> rcases hx2 with h2 | h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · have : x = W.outerDartCCW i0 := Subtype.ext (Prod.ext h1 (h2.trans (congrArg W.outerCycle.get hn0.symm)))
      rw [this]; simp
    · exact (hx_not_out ⟨i2, Subtype.ext (Prod.ext (h1.trans (congrArg W.outerCycle.get hn2.symm)) h2)⟩).elim
    · exact (hx_not_out ⟨i0, Subtype.ext (Prod.ext (h1.trans (congrArg W.outerCycle.get hn0.symm)) h2)⟩).elim
    · exact (hne (h1.trans h2.symm)).elim
    · have : x = W.outerDartCCW i1 := Subtype.ext (Prod.ext h1 (h2.trans (congrArg W.outerCycle.get hn1.symm)))
      rw [this]; simp
    · have : x = W.outerDartCCW i2 := Subtype.ext (Prod.ext h1 (h2.trans (congrArg W.outerCycle.get hn2.symm)))
      rw [this]; simp
    · exact (hx_not_out ⟨i1, Subtype.ext (Prod.ext (h1.trans (congrArg W.outerCycle.get hn1.symm)) h2)⟩).elim
    · exact (hne (h1.trans h2.symm)).elim
  have hccw_orb : orbitSet W.emb.φ d = {W.outerDartCCW i0, W.outerDartCCW i1, W.outerDartCCW i2} := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [W.inner_tri_of_not_outer hnd]
    calc ({W.outerDartCCW i0, W.outerDartCCW i1, W.outerDartCCW i2} : Finset (GraphDart W.G)).card
      _ ≤ ({W.outerDartCCW i1, W.outerDartCCW i2} : Finset (GraphDart W.G)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      _ = 3 := rfl
  have hout_orb : orbitSet W.emb.φ W.outerFaceDart = {W.outerDartCW i0, W.outerDartCW i1, W.outerDartCW i2} := by
    ext x
    rw [mem_orbitSet, ← W.isOuterDart_iff_sameCycle]
    simp only [isOuterDart, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [i0, i1, i2]
    · rintro (rfl | rfl | rfl)
      · exact ⟨i0, rfl⟩
      · exact ⟨i1, rfl⟩
      · exact ⟨i2, rfl⟩
  let S : Finset (GraphDart W.G) := orbitSet W.emb.φ W.outerFaceDart ∪ orbitSet W.emb.φ d
  have hS_α : ∀ x ∈ S, dartAlpha W.G x ∈ S := by
    intro x hx
    have hout_sub : ({W.outerDartCW i0, W.outerDartCW i1, W.outerDartCW i2} : Finset (GraphDart W.G)) ⊆ S := by
      rw [← hout_orb]; exact Finset.subset_union_left
    have hin_sub : ({W.outerDartCCW i0, W.outerDartCCW i1, W.outerDartCCW i2} : Finset (GraphDart W.G)) ⊆ S := by
      rw [← hccw_orb]; exact Finset.subset_union_right
    rcases Finset.mem_union.mp hx with h | h
    · rw [hout_orb] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hin_sub (by have : dartAlpha W.G (W.outerDartCW i0) = W.outerDartCCW i0 := Subtype.ext rfl; rw [this]; simp)
      · exact hin_sub (by have : dartAlpha W.G (W.outerDartCW i1) = W.outerDartCCW i1 := Subtype.ext rfl; rw [this]; simp)
      · exact hin_sub (by have : dartAlpha W.G (W.outerDartCW i2) = W.outerDartCCW i2 := Subtype.ext rfl; rw [this]; simp)
    · rw [hccw_orb] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hout_sub (by have : dartAlpha W.G (W.outerDartCCW i0) = W.outerDartCW i0 := Subtype.ext rfl; rw [this]; simp)
      · exact hout_sub (by have : dartAlpha W.G (W.outerDartCCW i1) = W.outerDartCW i1 := Subtype.ext rfl; rw [this]; simp)
      · exact hout_sub (by have : dartAlpha W.G (W.outerDartCCW i2) = W.outerDartCW i2 := Subtype.ext rfl; rw [this]; simp)
  have hS_σ : ∀ x ∈ S, W.emb.σ x ∈ S := by
    intro x hx
    have hσ_eq : W.emb.σ x = dartAlpha W.G (W.emb.φ⁻¹ x) := by
      apply (dartAlpha W.G).injective; rw [dartAlpha_inv]
      apply W.emb.φ.injective; rw [Perm.inv_def, Equiv.apply_symm_apply]
      change W.emb.σ⁻¹ (dartAlpha W.G (dartAlpha W.G (W.emb.σ x))) = x
      rw [dartAlpha_inv, Perm.inv_def]; exact Equiv.symm_apply_apply W.emb.σ x
    rw [hσ_eq]; apply hS_α
    simp only [S, Finset.mem_union, mem_orbitSet] at hx ⊢
    rcases hx with hx | hx
    · left; exact hx.trans ⟨-1, rfl⟩
    · right; exact hx.trans ⟨-1, rfl⟩
  have hall_S : ∀ x : GraphDart W.G, x ∈ S := by
    intro x
    have hreach : W.emb.toDartMap.MapReach W.outerFaceDart x := by
      rw [W.emb.toDartMap_mapReach_iff]
      apply W.hconn_active
      · classical simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨_, W.outerFaceDart.2⟩
      · classical simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨_, x.2⟩
    have h0 : W.outerFaceDart ∈ S := Finset.mem_union_left _ (mem_orbitSet_self _ _)
    induction hreach with
    | refl => exact h0
    | @tail b c _ hbc ih =>
      rcases hbc with rfl | rfl
      · exact hS_α b ih
      · exact hS_σ b ih
  have hcardD : Fintype.card (GraphDart W.G) ≤ 6 := by
    calc Fintype.card (GraphDart W.G) = (Finset.univ : Finset (GraphDart W.G)).card := rfl
      _ ≤ S.card := Finset.card_le_card (fun x _ => hall_S x)
      _ ≤ (orbitSet W.emb.φ W.outerFaceDart).card + (orbitSet W.emb.φ d).card := Finset.card_union_le _ _
      _ ≤ 3 + 3 := by
        rw [W.inner_tri_of_not_outer hnd, hout_orb]
        have hc : ({W.outerDartCW i0, W.outerDartCW i1, W.outerDartCW i2} : Finset (GraphDart W.G)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        omega
  classical
  have h2E := two_mul_numOrbits_involution W.emb.toDartMap.α_inv W.emb.toDartMap.α_no_fix
  change 2 * W.emb.toDartMap.numEdges = Fintype.card (GraphDart W.G) at h2E
  rw [W.emb.toDartMap_numEdges] at h2E
  have hgt' : 3 < W.G.edgeFinset.card := by unfold numEdges at hgt; convert hgt using 1
  omega

/-- Base case `K_3`: if `W.numEdges = 3`, then `W` is a single triangle with 1 inner face. -/
lemma K3_props (hm : W.numEdges = 3) :
    W.outerCycle.length = 3 ∧
    W.G = cycleGraph W.outerCycle W.houter_len ∧
    W.verts = W.outerCycle.toFinset ∧
    ∃ (ht : W.outerCycle.toFinset.card = 3), W.innerFaces = {⟨W.outerCycle.toFinset, ht⟩} := by
  classical
  have hcyc_le : cycleGraph W.outerCycle W.houter_len ≤ W.G := by
    intro u v huv
    rcases (cycleGraph_adj_iff W.outerCycle W.houter_len W.houter_nodup u v).mp huv with
      ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact W.houter_adj i
    · exact (W.G.adj_comm _ _).mp (W.houter_adj i)
  have hsub : (cycleGraph W.outerCycle W.houter_len).edgeFinset ⊆ W.G.edgeFinset := fun e he => by
    induction e using Sym2.ind with
    | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hcyc_le (SimpleGraph.mem_edgeFinset.mp he))
  have hm' : W.G.edgeFinset.card = 3 := by unfold numEdges at hm; convert hm using 1
  have hcard_le := Finset.card_le_card hsub
  rw [cycleGraph_card_edges W.outerCycle W.houter_len W.houter_nodup, hm'] at hcard_le
  have hlen3 : W.outerCycle.length = 3 := by have := W.houter_len; omega
  have hfin_eq : (cycleGraph W.outerCycle W.houter_len).edgeFinset = W.G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [cycleGraph_card_edges W.outerCycle W.houter_len W.houter_nodup, hlen3, hm'])
  have hG_eq : W.G = cycleGraph W.outerCycle W.houter_len := by
    ext u v
    have := Finset.ext_iff.mp hfin_eq s(u, v)
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using this.symm
  have hverts_eq : W.verts = W.outerCycle.toFinset := by
    apply Finset.Subset.antisymm _ W.outerCycle_subset_verts
    intro v hv
    rw [← W.hact] at hv
    simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨w, hvw⟩
    rw [hG_eq] at hvw
    rcases (cycleGraph_adj_iff W.outerCycle W.houter_len W.houter_nodup v w).mp hvw with
      ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact List.mem_toFinset.mpr (List.get_mem _ _)
  have hcard3 : W.outerCycle.toFinset.card = 3 := by
    rw [List.toFinset_card_of_nodup W.houter_nodup, hlen3]
  refine ⟨hlen3, hG_eq, hverts_eq, hcard3, ?_⟩
  ext t
  simp only [Finset.mem_singleton]
  constructor
  · intro ht
    apply Subtype.ext
    have hsub' : t.1 ⊆ W.outerCycle.toFinset := hverts_eq ▸ W.innerFace_subset_verts ht
    exact Finset.eq_of_subset_of_card_le hsub' (by rw [t.2, hcard3])
  · rintro rfl
    let d0 := W.outerDartCCW ⟨0, by omega⟩
    have hnd : ¬ W.isOuterDart d0 := W.outerDartCCW_not_outer _
    rw [W.mem_innerFaces_iff]
    refine ⟨d0, hnd, Subtype.ext ?_⟩
    have hsub' : (W.emb.triOfFaceDart d0 (W.inner_tri_of_not_outer hnd)).1 ⊆ W.outerCycle.toFinset :=
      hverts_eq ▸ W.innerFace_subset_verts ((W.mem_innerFaces_iff _).mpr ⟨d0, hnd, rfl⟩)
    exact Finset.eq_of_subset_of_card_le hsub'
      (by rw [(W.emb.triOfFaceDart d0 (W.inner_tri_of_not_outer hnd)).2, hcard3])

/-- Every `WTriangulation` has `3 ≤ W.numEdges`. -/
lemma three_le_numEdges : 3 ≤ W.numEdges := by
  classical
  have hcyc_le : cycleGraph W.outerCycle W.houter_len ≤ W.G := by
    intro u v huv
    rcases (cycleGraph_adj_iff W.outerCycle W.houter_len W.houter_nodup u v).mp huv with
      ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact W.houter_adj i
    · exact (W.G.adj_comm _ _).mp (W.houter_adj i)
  have hsub : (cycleGraph W.outerCycle W.houter_len).edgeFinset ⊆ W.G.edgeFinset := fun e he => by
    induction e using Sym2.ind with
    | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hcyc_le (SimpleGraph.mem_edgeFinset.mp he))
  have hcard_le := Finset.card_le_card hsub
  rw [cycleGraph_card_edges W.outerCycle W.houter_len W.houter_nodup] at hcard_le
  have hne : W.numEdges = W.G.edgeFinset.card := by unfold numEdges; convert rfl
  have := W.houter_len
  omega

/-- Mirror orientation of `W`: reverses `emb` and `outerCycle`, preserving `verts, G, innerFaces, numEdges`. -/
def mirror : WTriangulation V := by
  let C' := W.outerCycle.reverse
  have hlen_eq : C'.length = W.outerCycle.length := List.length_reverse
  have hL' : 3 ≤ C'.length := hlen_eq ▸ W.houter_len
  have hnodup' : C'.Nodup := List.nodup_reverse.mpr W.houter_nodup
  let revIdx : Fin C'.length → Fin W.outerCycle.length :=
    fun i => ⟨W.outerCycle.length - 1 - i.val, by have := W.houter_len; omega⟩
  have hget_rev : ∀ i : Fin C'.length, C'.get i = W.outerCycle.get (revIdx i) := fun i => by
    simp only [C', List.get_eq_getElem, List.getElem_reverse, revIdx]
  have hrev_next : ∀ i : Fin C'.length, revIdx (cycNext hL' i) = cycPrev W.houter_len (revIdx i) := fun i => by
    apply Fin.ext
    simp only [revIdx, cycNext, cycPrev, hlen_eq]
    have hi : i.val < W.outerCycle.length := hlen_eq ▸ i.isLt
    have hL := W.houter_len
    by_cases h1 : i.val + 1 < W.outerCycle.length
    · rw [Nat.mod_eq_of_lt h1]
      have h2 : W.outerCycle.length - 1 - i.val + W.outerCycle.length - 1 =
          (W.outerCycle.length - 1 - (i.val + 1)) + W.outerCycle.length := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have heq : i.val + 1 = W.outerCycle.length := by omega
      rw [heq, Nat.mod_self]
      have h2 : W.outerCycle.length - 1 - i.val = 0 := by omega
      rw [h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hrev_prev : ∀ i : Fin C'.length, revIdx (cycPrev hL' i) = cycNext W.houter_len (revIdx i) := fun i => by
    have := hrev_next (cycPrev hL' i)
    rw [cycNext_cycPrev] at this
    have := congrArg (cycNext W.houter_len) this
    rw [cycNext_cycPrev] at this
    exact this.symm
  have hadj' : ∀ i : Fin C'.length, W.G.Adj (C'.get i) (C'.get (cycNext hL' i)) := fun i => by
    rw [hget_rev i, hget_rev (cycNext hL' i), hrev_next i]
    have h := W.houter_adj (cycPrev W.houter_len (revIdx i))
    rw [cycNext_cycPrev] at h
    exact (W.G.adj_comm _ _).mp h
  have hφ' : ∀ i : Fin C'.length,
      (W.emb.mirror.φ ⟨(C'.get (cycNext hL' i), C'.get i), (W.G.adj_comm _ _).mp (hadj' i)⟩).1 =
      (C'.get i, C'.get (cycPrev hL' i)) := fun i => by
    let d : GraphDart W.G := ⟨(C'.get (cycNext hL' i), C'.get i), (W.G.adj_comm _ _).mp (hadj' i)⟩
    change (W.emb.mirror.φ d).1 = (C'.get i, C'.get (cycPrev hL' i))
    rw [W.emb.mirror_φ_apply d]
    have hda : dartAlpha W.G d = W.outerDartCW (cycPrev W.houter_len (revIdx i)) := by
      apply Subtype.ext
      change (d.1.2, d.1.1) = (W.outerCycle.get (cycNext W.houter_len (cycPrev W.houter_len (revIdx i))),
                               W.outerCycle.get (cycPrev W.houter_len (revIdx i)))
      rw [cycNext_cycPrev]
      exact Prod.ext (hget_rev i) ((hget_rev (cycNext hL' i)).trans (congrArg _ (hrev_next i)))
    have hφi : W.emb.φ⁻¹ (dartAlpha W.G d) = W.outerDartCW (revIdx i) := by
      rw [hda]
      apply W.emb.φ.injective
      rw [Perm.inv_def, Equiv.apply_symm_apply, W.outer_φ_step (revIdx i)]
    rw [hφi]
    change (W.outerCycle.get (revIdx i), W.outerCycle.get (cycNext W.houter_len (revIdx i))) = _
    rw [← hget_rev i, ← hrev_prev i, ← hget_rev (cycPrev hL' i)]
  have hnot_outer_iff : ∀ d : GraphDart W.G,
      (∀ i : Fin C'.length, d.1 ≠ (C'.get (cycNext hL' i), C'.get i)) ↔
      ¬ W.isOuterDart (dartAlpha W.G d) := fun d => by
    constructor
    · rintro h ⟨j, hj⟩
      let i : Fin C'.length := ⟨W.outerCycle.length - 1 - (cycNext W.houter_len j).val, by
        have := W.houter_len; omega⟩
      have hri : revIdx i = cycNext W.houter_len j := by
        apply Fin.ext; simp only [revIdx, i]; omega
      apply h i
      have hda := congrArg (fun u : GraphDart W.G => (u.1.2, u.1.1)) hj
      change d.1 = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) at hda
      rw [hda, hget_rev i, hget_rev (cycNext hL' i), hrev_next i, hri, cycPrev_cycNext]
    · intro hnot i hi
      apply hnot
      refine ⟨cycPrev W.houter_len (revIdx i), Subtype.ext ?_⟩
      change (d.1.2, d.1.1) = (W.outerCycle.get (cycNext W.houter_len (cycPrev W.houter_len (revIdx i))),
                              W.outerCycle.get (cycPrev W.houter_len (revIdx i)))
      rw [cycNext_cycPrev, hi, hget_rev i, hget_rev (cycNext hL' i), hrev_next i]
  exact
    { verts := W.verts
      G := W.G
      hsupp := W.hsupp
      emb := W.emb.mirror
      hact := W.hact
      hconn := W.hconn
      outerCycle := C'
      houter_len := hL'
      houter_nodup := hnodup'
      houter_adj := hadj'
      houter_φ := hφ'
      hinner_tri := fun d hd => by
        rw [W.emb.mirror_orbitSet_card]
        exact W.inner_tri_of_not_outer ((hnot_outer_iff d).mp hd)
      hno_sep3 := fun x y z hxy hyz hzx hne => by
        have hfin : C'.toFinset = W.outerCycle.toFinset := by ext v; simp [C']
        obtain ⟨d, hnot, hverts⟩ := W.hno_sep3 x y z hxy hyz hzx (hfin ▸ hne)
        have hnd : ¬ W.isOuterDart d := fun ⟨i, hi⟩ => hnot i (congrArg Subtype.val hi)
        refine ⟨dartAlpha W.G d, (hnot_outer_iff (dartAlpha W.G d)).mpr (by rwa [dartAlpha_inv]), ?_⟩
        rw [W.emb.mirror_faceVerts, dartAlpha_inv]; exact hverts }

lemma mirror_verts : W.mirror.verts = W.verts := rfl
lemma mirror_G : W.mirror.G = W.G := rfl
lemma mirror_outerCycle : W.mirror.outerCycle = W.outerCycle.reverse := rfl
lemma mirror_numEdges : W.mirror.numEdges = W.numEdges := rfl

lemma mirror_innerFaces : W.mirror.innerFaces = W.innerFaces := by
  have hlen : W.mirror.outerCycle.length = W.outerCycle.length := by
    rw [W.mirror_outerCycle, List.length_reverse]
  let revIdx : Fin W.mirror.outerCycle.length → Fin W.outerCycle.length :=
    fun i => ⟨W.outerCycle.length - 1 - i.val, by have := W.houter_len; omega⟩
  have hget_rev : ∀ i : Fin W.mirror.outerCycle.length,
      W.mirror.outerCycle.get i = W.outerCycle.get (revIdx i) := fun i => by
    have h1 : W.mirror.outerCycle[i.val]'(i.isLt) = W.outerCycle.reverse[i.val]'(by rw [List.length_reverse, ← hlen]; exact i.isLt) := rfl
    simpa only [List.get_eq_getElem, List.getElem_reverse, revIdx] using h1
  have hrev_next : ∀ i : Fin W.mirror.outerCycle.length,
      revIdx (cycNext W.mirror.houter_len i) = cycPrev W.houter_len (revIdx i) := fun i => by
    apply Fin.ext
    simp only [revIdx, cycNext, cycPrev, hlen]
    have hi : i.val < W.outerCycle.length := hlen ▸ i.isLt
    have hL := W.houter_len
    by_cases h1 : i.val + 1 < W.outerCycle.length
    · rw [Nat.mod_eq_of_lt h1]
      have h2 : W.outerCycle.length - 1 - i.val + W.outerCycle.length - 1 =
          (W.outerCycle.length - 1 - (i.val + 1)) + W.outerCycle.length := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have heq : i.val + 1 = W.outerCycle.length := by omega
      rw [heq, Nat.mod_self]
      have h2 : W.outerCycle.length - 1 - i.val = 0 := by omega
      rw [h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have houter_iff : ∀ d : GraphDart W.G,
      W.mirror.isOuterDart d ↔ W.isOuterDart (dartAlpha W.G d) := fun d => by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨cycPrev W.houter_len (revIdx i), Subtype.ext ?_⟩
      have h1 : (dartAlpha W.G d).1 = (W.mirror.outerCycle.get i, W.mirror.outerCycle.get (cycNext W.mirror.houter_len i)) :=
        congrArg (fun u : GraphDart W.G => (u.1.2, u.1.1)) hi
      rw [h1, hget_rev i, hget_rev (cycNext W.mirror.houter_len i), hrev_next i]
      change (W.outerCycle.get (revIdx i), W.outerCycle.get (cycPrev W.houter_len (revIdx i))) =
        (W.outerCycle.get (cycNext W.houter_len (cycPrev W.houter_len (revIdx i))),
         W.outerCycle.get (cycPrev W.houter_len (revIdx i)))
      rw [cycNext_cycPrev]
    · rintro ⟨j, hj⟩
      let i : Fin W.mirror.outerCycle.length :=
        ⟨W.outerCycle.length - 1 - (cycNext W.houter_len j).val, by rw [hlen]; have := W.houter_len; omega⟩
      have hri : revIdx i = cycNext W.houter_len j := by
        apply Fin.ext; simp only [revIdx, i]; have := (cycNext W.houter_len j).isLt; omega
      refine ⟨i, Subtype.ext ?_⟩
      have h1 : d.1 = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) :=
        congrArg (fun u : GraphDart W.G => (u.1.2, u.1.1)) hj
      rw [h1]
      change (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) =
        (W.mirror.outerCycle.get (cycNext W.mirror.houter_len i), W.mirror.outerCycle.get i)
      rw [hget_rev i, hget_rev (cycNext W.mirror.houter_len i), hrev_next i, hri, cycPrev_cycNext]
  ext t
  simp only [mem_innerFaces_iff]
  constructor
  · rintro ⟨d, hnd, rfl⟩
    have hnd' : ¬ W.isOuterDart (dartAlpha W.G d) := fun h => hnd ((houter_iff d).mpr h)
    refine ⟨dartAlpha W.G d, hnd', Subtype.ext ?_⟩
    change (orbitSet W.emb.φ (dartAlpha W.G d)).image (fun e => e.1.1) =
      (orbitSet W.emb.mirror.φ d).image (fun e => e.1.1)
    exact (W.emb.mirror_faceVerts d).symm
  · rintro ⟨d, hnd, rfl⟩
    have hnd' : ¬ W.mirror.isOuterDart (dartAlpha W.G d) := fun h =>
      hnd (by have := (houter_iff (dartAlpha W.G d)).mp h; rwa [dartAlpha_inv] at this)
    refine ⟨dartAlpha W.G d, hnd', Subtype.ext ?_⟩
    change (orbitSet W.emb.mirror.φ (dartAlpha W.G d)).image (fun e => e.1.1) =
      (orbitSet W.emb.φ d).image (fun e => e.1.1)
    rw [W.emb.mirror_faceVerts, dartAlpha_inv]

end WTriangulation

/-- Convert a `PlanarTriangulation` with no separating 3-cycles to a `WTriangulation`
with outer cycle `[T.outerA, T.outerB, T.outerC]`. -/
def PlanarTriangulation.toWTriangulation (T : PlanarTriangulation V)
    (hno_sep : ∀ x y z : V, ¬ T.IsSeparating3Cycle x y z) :
    WTriangulation V := by
  let C : List V := [T.outerA, T.outerB, T.outerC]
  have hL : 3 ≤ C.length := le_rfl
  have hnodup : C.Nodup := by simp [C, T.outer_ne_ab, T.outer_ne_bc, T.outer_ne_ca.symm]
  have h0 : cycNext hL ⟨0, by simp [C]⟩ = ⟨1, by simp [C]⟩ := Fin.ext (by simp [cycNext, C])
  have h1 : cycNext hL ⟨1, by simp [C]⟩ = ⟨2, by simp [C]⟩ := Fin.ext (by simp [cycNext, C])
  have h2 : cycNext hL ⟨2, by simp [C]⟩ = ⟨0, by simp [C]⟩ := Fin.ext (by simp [cycNext, C])
  have hp0 : cycPrev hL ⟨0, by simp [C]⟩ = ⟨2, by simp [C]⟩ := Fin.ext (by simp [cycPrev, C])
  have hp1 : cycPrev hL ⟨1, by simp [C]⟩ = ⟨0, by simp [C]⟩ := Fin.ext (by simp [cycPrev, C])
  have hp2 : cycPrev hL ⟨2, by simp [C]⟩ = ⟨1, by simp [C]⟩ := Fin.ext (by simp [cycPrev, C])
  have hadj : ∀ i : Fin C.length, T.G.Adj (C.get i) (C.get (cycNext hL i)) := by
    intro ⟨i, hi⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [C] at hi; omega
    rcases hi' with rfl | rfl | rfl
    · rw [h0]; exact T.houter_ab
    · rw [h1]; exact T.houter_bc
    · rw [h2]; exact T.houter_ca
  have hφ : ∀ i : Fin C.length,
      (T.emb.φ ⟨(C.get (cycNext hL i), C.get i), (T.G.adj_comm _ _).mp (hadj i)⟩).1 =
      (C.get i, C.get (cycPrev hL i)) := by
    intro ⟨i, hi⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [C] at hi; omega
    rcases hi' with rfl | rfl | rfl
    · have heq : (⟨(C.get (cycNext hL ⟨0, hi⟩), C.get ⟨0, hi⟩), (T.G.adj_comm _ _).mp (hadj ⟨0, hi⟩)⟩ : GraphDart T.G) =
          T.outerFaceDartBA := Subtype.ext (by dsimp only [outerFaceDartBA]; rw [h0]; rfl)
      rw [heq, T.outer_φ_ba, hp0]; rfl
    · have heq : (⟨(C.get (cycNext hL ⟨1, hi⟩), C.get ⟨1, hi⟩), (T.G.adj_comm _ _).mp (hadj ⟨1, hi⟩)⟩ : GraphDart T.G) =
          T.outerFaceDartCB := Subtype.ext (by dsimp only [outerFaceDartCB]; rw [h1]; rfl)
      rw [heq, T.outer_φ_cb, hp1]; rfl
    · have heq : (⟨(C.get (cycNext hL ⟨2, hi⟩), C.get ⟨2, hi⟩), (T.G.adj_comm _ _).mp (hadj ⟨2, hi⟩)⟩ : GraphDart T.G) =
          T.outerFaceDart := Subtype.ext (by dsimp only [outerFaceDart]; rw [h2]; rfl)
      rw [heq, T.outer_φ_ac, hp2]; rfl
  exact
    { verts := T.verts
      G := T.G
      hsupp := T.hsupp
      emb := T.emb
      hact := T.hact
      hconn := T.hconn
      outerCycle := C
      houter_len := hL
      houter_nodup := hnodup
      houter_adj := hadj
      houter_φ := hφ
      hinner_tri := fun d _ => T.htri d
      hno_sep3 := fun x y z hxy hyz hzx hne => by
        have hnot := hno_sep x y z
        simp only [PlanarTriangulation.IsSeparating3Cycle, not_and, not_forall, Classical.not_not] at hnot
        obtain ⟨d, hd⟩ := hnot hxy hyz hzx
        refine ⟨d, ?_, hd⟩
        intro ⟨i, hi⟩ hdi
        apply hne
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [C] at hi; omega
        have hsc : T.emb.φ.SameCycle T.outerFaceDart d := by
          rw [← mem_orbitSet]
          change d ∈ T.outerFaceOrbit
          rw [T.outerFaceOrbit_mem_iff]
          rcases hi' with rfl | rfl | rfl
          · right; right; exact Subtype.ext (by rw [hdi, h0]; rfl)
          · right; left; exact Subtype.ext (by rw [hdi, h1]; rfl)
          · left; exact Subtype.ext (by rw [hdi, h2]; rfl)
        have htri_eq := congrArg Subtype.val (T.emb.triOfFaceDart_sameCycle (T.htri _) (T.htri _) hsc)
        rw [T.outerTri_eq_triOfFaceDart] at htri_eq
        rw [← hd, ← htri_eq]
        ext v; simp [C, PlanarTriangulation.outerTri, mkTri] }

lemma PlanarTriangulation.toWTriangulation_innerFaces (T : PlanarTriangulation V)
    (hno_sep : ∀ x y z : V, ¬ T.IsSeparating3Cycle x y z) :
    (T.toWTriangulation hno_sep).innerFaces = T.innerFaces := by
  have hout_iff : ∀ d : GraphDart T.G,
      (T.toWTriangulation hno_sep).isOuterDart d ↔ T.emb.φ.SameCycle T.outerFaceDart d := by
    intro d
    rw [← mem_orbitSet]
    change (T.toWTriangulation hno_sep).isOuterDart d ↔ d ∈ T.outerFaceOrbit
    rw [T.outerFaceOrbit_mem_iff]
    constructor
    · rintro ⟨⟨i, hi⟩, hdi⟩
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [toWTriangulation] at hi; omega
      rcases hi' with rfl | rfl | rfl
      · right; right; exact Subtype.ext (by rw [hdi]; simp [WTriangulation.outerDartCW, toWTriangulation, cycNext, outerFaceDartBA])
      · right; left; exact Subtype.ext (by rw [hdi]; simp [WTriangulation.outerDartCW, toWTriangulation, cycNext, outerFaceDartCB])
      · left; exact Subtype.ext (by rw [hdi]; simp [WTriangulation.outerDartCW, toWTriangulation, cycNext, outerFaceDart])
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨2, by simp [toWTriangulation]⟩, Subtype.ext (by simp [WTriangulation.outerDartCW, toWTriangulation, cycNext, outerFaceDart])⟩
      · exact ⟨⟨1, by simp [toWTriangulation]⟩, Subtype.ext (by simp [WTriangulation.outerDartCW, toWTriangulation, cycNext, outerFaceDartCB])⟩
      · exact ⟨⟨0, by simp [toWTriangulation]⟩, Subtype.ext (by simp [WTriangulation.outerDartCW, toWTriangulation, cycNext, outerFaceDartBA])⟩
  ext t
  simp only [WTriangulation.mem_innerFaces_iff, PlanarTriangulation.mem_innerFaces_iff]
  constructor
  · rintro ⟨d, hnd, rfl⟩
    exact ⟨d, fun h => hnd ((hout_iff d).mpr h), rfl⟩
  · rintro ⟨d, hnd, rfl⟩
    exact ⟨d, fun h => hnd ((hout_iff d).mp h), rfl⟩

/-! ### `extractInsideCycle`: Cutting Along Any Simple CCW Cycle -/

section ExtractInsideCycle

variable (W : WTriangulation V)

/-- Packaged result of extracting the sub-WTriangulation on and inside a simple CCW cycle `C`. -/
structure ExtractCycleResult
    (C : List V) (hL : 3 ≤ C.length) (hnodup : C.Nodup)
    (hadj : ∀ i : Fin C.length, W.G.Adj (C.get i) (C.get (cycNext hL i))) where
  res : UnzipCycleResult W.emb C hL hnodup hadj
  W_in : WTriangulation V
  hW_in_G : W_in.G = res.G_int
  hW_in_verts : W_in.verts = GenusZeroMap.activeVerts res.G_int
  hW_in_outer : W_in.outerCycle = C
  houter_ext : ∀ d : GraphDart W.G, W.isOuterDart d → ¬ res.isIntDart d
  hle : W_in.G ≤ W.G
  hverts_sub : W_in.verts ⊆ W.verts
  hfaces_sub : W_in.innerFaces ⊆ W.innerFaces
  hfaces_iff : ∀ t : Tri V, t ∈ W_in.innerFaces ↔
    ∃ (d : GraphDart W.G) (hnd : ¬ W.isOuterDart d),
      res.isIntDart d ∧ W.emb.triOfFaceDart d (W.inner_tri_of_not_outer hnd) = t
  hlt_of_ext_edge : ∀ u v : V, W.G.Adj u v → ¬ W_in.G.Adj u v → W_in.numEdges < W.numEdges
  hlt_of_ext_vert : ∀ v ∈ W.verts, v ∉ W_in.verts → W_in.numEdges < W.numEdges

/-- Core extractor: given `res := W.emb.unzipCycle ...` and `¬ res.isIntDart W.outerFaceDart`,
builds `ExtractCycleResult`. -/
def WTriangulation.extractInsideCycleCore
    (C : List V) (hL : 3 ≤ C.length) (hnodup : C.Nodup)
    (hadj : ∀ i : Fin C.length, W.G.Adj (C.get i) (C.get (cycNext hL i)))
    (res : UnzipCycleResult W.emb C hL hnodup hadj)
    (houter0 : ¬ res.isIntDart W.outerFaceDart) :
    ExtractCycleResult W C hL hnodup hadj := by
  have houter_ext : ∀ d : GraphDart W.G, W.isOuterDart d → ¬ res.isIntDart d := by
    intro d hd
    have hsc := (W.isOuterDart_iff_sameCycle d).mp hd
    obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq; clear hsc hd
    induction k with
    | zero => exact houter0
    | succ m ihm =>
      rw [pow_succ', Perm.mul_apply]
      intro h; exact ihm ((res.hisInt_φ _).mp h)
  have hsupp_in : SupportedOn res.G_int (GenusZeroMap.activeVerts res.G_int) := fun u v huv => by
    classical
    simp [GenusZeroMap.activeVerts]
    exact ⟨⟨v, huv⟩, ⟨u, (res.G_int.adj_comm _ _).mp huv⟩⟩
  have hadj_in : ∀ i : Fin C.length, res.G_int.Adj (C.get i) (C.get (cycNext hL i)) := fun i =>
    res.hcyc_int ((cycleGraph_adj_iff C hL hnodup _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
  have hinner_tri : ∀ d : GraphDart res.G_int,
      (∀ i : Fin C.length, d.1 ≠ (C.get (cycNext hL i), C.get i)) →
      (orbitSet res.M_int.φ d).card = 3 := by
    intro d hnot
    let dW : GraphDart W.G := ⟨d.1, res.hint_le d.2⟩
    have his : res.isIntDart dW := (res.hint_φ_old d hnot).2
    have hnot_out : ¬ W.isOuterDart dW := fun ho => houter_ext dW ho his
    obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hint_orbit_eq dW his
    have hdeq : d' = d := Subtype.ext hd'_val
    rw [hdeq] at horb_eq
    have h1 := Finset.card_image_of_injective (orbitSet res.M_int.φ d) Subtype.val_injective
    have h2 := Finset.card_image_of_injective (orbitSet W.emb.φ dW) Subtype.val_injective
    rw [← h1, horb_eq, h2]
    exact W.inner_tri_of_not_outer hnot_out
  have hno_sep3 : ∀ x y z : V, res.G_int.Adj x y → res.G_int.Adj y z → res.G_int.Adj z x →
      ({x, y, z} : Finset V) ≠ C.toFinset →
      ∃ d : GraphDart res.G_int,
        (∀ i : Fin C.length, d.1 ≠ (C.get (cycNext hL i), C.get i)) ∧
        (orbitSet res.M_int.φ d).image (fun u => u.1.1) = {x, y, z} := by
    intro x y z hxy hyz hzx hneC
    have hxyW := res.hint_le hxy
    have hyzW := res.hint_le hyz
    have hzxW := res.hint_le hzx
    have hneOut : ({x, y, z} : Finset V) ≠ W.outerCycle.toFinset := by
      intro heq
      have hedge_in_cyc : ∀ u v : V, res.G_int.Adj u v →
          (∃ d : GraphDart W.G, d.1 = (u, v) ∧ ¬ res.isIntDart d) →
          (cycleGraph C hL).Adj u v := by
        intro u v huvI ⟨d, hd1, hdE⟩
        have huvW : W.G.Adj u v := res.hint_le huvI
        have hdeq : (⟨(u, v), huvW⟩ : GraphDart W.G) = d := Subtype.ext hd1.symm
        have huvE : res.G_ext.Adj u v := (res.hG_ext_adj_iff u v).mpr (Or.inl ⟨huvW, hdeq.symm ▸ hdE⟩)
        rw [← res.hinf]; exact ⟨huvI, huvE⟩
      have hlen3 : W.outerCycle.length = 3 := by
        have hc := Finset.card_insert_of_notMem (a := x) (s := {y, z})
          (by simp [res.G_int.ne_of_adj hxy, (res.G_int.ne_of_adj hzx).symm])
        rw [Finset.card_pair (res.G_int.ne_of_adj hyz)] at hc
        rw [heq, List.toFinset_card_of_nodup W.houter_nodup] at hc
        exact hc
      have hpair_ext : ∀ u v : V, u ≠ v → u ∈ W.outerCycle.toFinset → v ∈ W.outerCycle.toFinset →
          ∃ d : GraphDart W.G, (d.1 = (u, v) ∨ d.1 = (v, u)) ∧ ¬ res.isIntDart d := by
        intro u v huv hu hv
        obtain ⟨iu, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hu)
        obtain ⟨iv, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
        have hiu_ne_iv : iu.val ≠ iv.val := fun h => huv (congrArg W.outerCycle.get (Fin.ext h))
        have hcases : cycNext W.houter_len iu = iv ∨ cycNext W.houter_len iv = iu := by
          have := iu.isLt; have := iv.isLt
          have hiu_c : iu.val = 0 ∨ iu.val = 1 ∨ iu.val = 2 := by omega
          have hiv_c : iv.val = 0 ∨ iv.val = 1 ∨ iv.val = 2 := by omega
          rcases hiu_c with h1 | h1 | h1 <;> rcases hiv_c with h2 | h2 | h2
          · exact (hiu_ne_iv (h1.trans h2.symm)).elim
          · left; apply Fin.ext; simp [cycNext, h1, h2, hlen3]
          · right; apply Fin.ext; simp [cycNext, h1, h2, hlen3]
          · right; apply Fin.ext; simp [cycNext, h1, h2, hlen3]
          · exact (hiu_ne_iv (h1.trans h2.symm)).elim
          · left; apply Fin.ext; simp [cycNext, h1, h2, hlen3]
          · left; apply Fin.ext; simp [cycNext, h1, h2, hlen3]
          · right; apply Fin.ext; simp [cycNext, h1, h2, hlen3]
          · exact (hiu_ne_iv (h1.trans h2.symm)).elim
        rcases hcases with rfl | rfl
        · exact ⟨W.outerDartCW iu, Or.inr rfl, houter_ext _ ⟨iu, rfl⟩⟩
        · exact ⟨W.outerDartCW iv, Or.inl rfl, houter_ext _ ⟨iv, rfl⟩⟩
      have htoC : ∀ u v : V, res.G_int.Adj u v → u ∈ ({x, y, z} : Finset V) → v ∈ ({x, y, z} : Finset V) →
          (cycleGraph C hL).Adj u v := by
        intro u v huv hu hv
        obtain ⟨d, h1 | h1, hdE⟩ := hpair_ext u v (res.G_int.ne_of_adj huv) (heq ▸ hu) (heq ▸ hv)
        · exact hedge_in_cyc u v huv ⟨d, h1, hdE⟩
        · exact ((cycleGraph C hL).adj_comm _ _).mp
            (hedge_in_cyc v u ((res.G_int.adj_comm _ _).mp huv) ⟨d, h1, hdE⟩)
      exact hneC (cycleGraph_triangle_eq_toFinset hnodup
        (htoC x y hxy (by simp) (by simp))
        (htoC y z hyz (by simp) (by simp))
        (htoC z x hzx (by simp) (by simp)))
    obtain ⟨d, hnotW, hvertsW⟩ := W.hno_sep3 x y z hxyW hyzW hzxW hneOut
    have hndW : ¬ W.isOuterDart d := fun ⟨i, hi⟩ => hnotW i (congrArg Subtype.val hi)
    have his : res.isIntDart d := by
      by_contra hdE
      have hp := W.emb.triFace_props d (W.inner_tri_of_not_outer hndW)
      have hed_ext : ∀ e ∈ orbitSet W.emb.φ d, res.G_ext.Adj e.1.1 e.1.2 := fun e he => by
        have heE : ¬ res.isIntDart e := by
          obtain ⟨k, rfl⟩ := (mem_orbitSet.mp he).exists_nat_pow_eq
          clear he
          induction k with
          | zero => exact hdE
          | succ m ihm => rw [pow_succ', Perm.mul_apply]; intro h; exact ihm ((res.hisInt_φ _).mp h)
        exact (res.hG_ext_adj_iff _ _).mpr (Or.inl ⟨e.2, heE⟩)
      have htri_verts : ({d.1.1, d.1.2, (W.emb.φ d).1.2} : Finset V) = {x, y, z} := by
        have := W.emb.triOfFaceDart_eq_mkTri d (W.inner_tri_of_not_outer hndW)
        exact this.symm.trans hvertsW
      have hall_ext : ∀ u v : V, u ≠ v → u ∈ ({x, y, z} : Finset V) → v ∈ ({x, y, z} : Finset V) →
          res.G_ext.Adj u v := by
        intro u v huv hu hv
        rw [← htri_verts] at hu hv
        have he0 : res.G_ext.Adj d.1.1 d.1.2 := hed_ext d (mem_orbitSet_self _ _)
        have he1 : res.G_ext.Adj d.1.2 (W.emb.φ d).1.2 := by
          have := hed_ext (W.emb.φ d) (mem_orbitSet.mpr ⟨1, rfl⟩)
          rwa [hp.2.2.2.2.2.2.1] at this
        have he2 : res.G_ext.Adj (W.emb.φ d).1.2 d.1.1 := by
          have := hed_ext (W.emb.φ (W.emb.φ d)) (mem_orbitSet.mpr ⟨2, rfl⟩)
          rwa [hp.2.2.2.2.2.2.2.1] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact he0
        · exact (res.G_ext.adj_comm _ _).mp he2
        · exact (res.G_ext.adj_comm _ _).mp he0
        · exact (huv rfl).elim
        · exact he1
        · exact he2
        · exact (res.G_ext.adj_comm _ _).mp he1
        · exact (huv rfl).elim
      have hxyC : (cycleGraph C hL).Adj x y := res.hinf ▸ ⟨hxy, hall_ext x y (res.G_int.ne_of_adj hxy) (by simp) (by simp)⟩
      have hyzC : (cycleGraph C hL).Adj y z := res.hinf ▸ ⟨hyz, hall_ext y z (res.G_int.ne_of_adj hyz) (by simp) (by simp)⟩
      have hzxC : (cycleGraph C hL).Adj z x := res.hinf ▸ ⟨hzx, hall_ext z x (res.G_int.ne_of_adj hzx) (by simp) (by simp)⟩
      exact hneC (cycleGraph_triangle_eq_toFinset hnodup hxyC hyzC hzxC)
    obtain ⟨d', _, hd'_not, horb_eq⟩ := res.hint_orbit_eq d his
    refine ⟨d', hd'_not, ?_⟩
    have h1 : (orbitSet res.M_int.φ d').image (fun u => u.1.1) =
        ((orbitSet res.M_int.φ d').image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
    have h2 : (orbitSet W.emb.φ d).image (fun u => u.1.1) =
        ((orbitSet W.emb.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
    rw [h1, horb_eq, ← h2, hvertsW]
  let W_in : WTriangulation V :=
    { verts := GenusZeroMap.activeVerts res.G_int
      G := res.G_int
      hsupp := hsupp_in
      emb := res.M_int
      hact := rfl
      hconn := res.hint_conn
      outerCycle := C
      houter_len := hL
      houter_nodup := hnodup
      houter_adj := hadj_in
      houter_φ := res.hint_φ_cyc
      hinner_tri := hinner_tri
      hno_sep3 := hno_sep3 }
  have hfaces_iff : ∀ t : Tri V, t ∈ W_in.innerFaces ↔
      ∃ (d : GraphDart W.G) (hnd : ¬ W.isOuterDart d),
        res.isIntDart d ∧ W.emb.triOfFaceDart d (W.inner_tri_of_not_outer hnd) = t := by
    intro t
    rw [W_in.mem_innerFaces_iff]
    constructor
    · rintro ⟨d, hnd_in, rfl⟩
      have hnot_cyc : ∀ i : Fin C.length, d.1 ≠ (C.get (cycNext hL i), C.get i) :=
        fun i hi => hnd_in ⟨i, Subtype.ext hi⟩
      let dW : GraphDart W.G := ⟨d.1, res.hint_le d.2⟩
      have his : res.isIntDart dW := (res.hint_φ_old d hnot_cyc).2
      have hndW : ¬ W.isOuterDart dW := fun ho => houter_ext dW ho his
      obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hint_orbit_eq dW his
      have hdeq : d' = d := Subtype.ext hd'_val
      rw [hdeq] at horb_eq
      refine ⟨dW, hndW, his, Subtype.ext ?_⟩
      change (orbitSet W.emb.φ dW).image (fun u => u.1.1) = (orbitSet res.M_int.φ d).image (fun u => u.1.1)
      have h1 : (orbitSet res.M_int.φ d).image (fun u => u.1.1) = ((orbitSet res.M_int.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet W.emb.φ dW).image (fun u => u.1.1) = ((orbitSet W.emb.φ dW).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, h2, horb_eq]
    · rintro ⟨d, _, his, rfl⟩
      obtain ⟨d', _, hd'_not, horb_eq⟩ := res.hint_orbit_eq d his
      have hnd_in : ¬ W_in.isOuterDart d' := fun ⟨i, hi⟩ => hd'_not i (congrArg Subtype.val hi)
      refine ⟨d', hnd_in, Subtype.ext ?_⟩
      change (orbitSet res.M_int.φ d').image (fun u => u.1.1) = (orbitSet W.emb.φ d).image (fun u => u.1.1)
      have h1 : (orbitSet res.M_int.φ d').image (fun u => u.1.1) = ((orbitSet res.M_int.φ d').image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet W.emb.φ d).image (fun u => u.1.1) = ((orbitSet W.emb.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, h2, horb_eq]
  have hlt_edge : ∀ u v : V, W.G.Adj u v → ¬ W_in.G.Adj u v → W_in.numEdges < W.numEdges := by
    classical
    intro u v huv hnot
    have hsub : W_in.G.edgeFinset ⊂ W.G.edgeFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e he => ?_, fun heq => hnot ?_⟩
      · induction e using Sym2.ind with
        | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (res.hint_le (SimpleGraph.mem_edgeFinset.mp he))
      · have : s(u, v) ∈ W_in.G.edgeFinset := heq ▸ SimpleGraph.mem_edgeFinset.mpr huv
        exact SimpleGraph.mem_edgeFinset.mp this
    have hcard := Finset.card_lt_card hsub
    have h1 : W_in.numEdges = W_in.G.edgeFinset.card := by unfold WTriangulation.numEdges; convert rfl
    have h2 : W.numEdges = W.G.edgeFinset.card := by unfold WTriangulation.numEdges; convert rfl
    omega
  exact
    { res := res
      W_in := W_in
      hW_in_G := rfl
      hW_in_verts := rfl
      hW_in_outer := rfl
      houter_ext := houter_ext
      hle := res.hint_le
      hverts_sub := fun v hv => by
        rw [← W.hact, ← res.hverts_union]; exact Finset.mem_union_left _ hv
      hfaces_sub := fun t ht => by
        rcases (hfaces_iff t).mp ht with ⟨d, hnd, _, rfl⟩
        exact (W.mem_innerFaces_iff _).mpr ⟨d, hnd, rfl⟩
      hfaces_iff := hfaces_iff
      hlt_of_ext_edge := hlt_edge
      hlt_of_ext_vert := fun v hvW hvNot => by
        rw [← W.hact] at hvW
        classical
        simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hvW
        rcases hvW with ⟨w, hvw⟩
        apply hlt_edge v w hvw
        intro hvwI
        exact hvNot (by simp only [W_in, GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hvwI⟩) }

/-- Extract the sub-WTriangulation inside any simple CCW cycle `C` that shares at least one
CCW outer boundary edge `(C[i], C[i+1]) = (W.outerCycle[j], W.outerCycle[j+1])` with `W`. -/
def WTriangulation.extractInsideCycle
    (C : List V) (hL : 3 ≤ C.length) (hnodup : C.Nodup)
    (hadj : ∀ i : Fin C.length, W.G.Adj (C.get i) (C.get (cycNext hL i)))
    (hshared : ∃ (i : Fin C.length) (j : Fin W.outerCycle.length),
      C.get i = W.outerCycle.get j ∧
      C.get (cycNext hL i) = W.outerCycle.get (cycNext W.houter_len j)) :
    ExtractCycleResult W C hL hnodup hadj := by
  let res := W.emb.unzipCycle W.hconn_active C hL hnodup hadj
  have houter0 : ¬ res.isIntDart W.outerFaceDart := by
    rcases hshared with ⟨i, j, hi, hni⟩
    have hcw_eq : W.outerDartCW j =
        ⟨(C.get (cycNext hL i), C.get i), (W.G.adj_comm _ _).mp (hadj i)⟩ :=
      Subtype.ext (Prod.ext hni.symm hi.symm)
    have hj_ext : ¬ res.isIntDart (W.outerDartCW j) := hcw_eq ▸ res.hisInt_cyc_bwd i
    have hsc := W.outerDartCW_sameCycle j ⟨0, by have := W.houter_len; omega⟩
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    change (W.emb.φ ^ k) (W.outerDartCW j) = W.outerFaceDart at hk
    rw [← hk]
    clear hk hsc
    induction k with
    | zero => exact hj_ext
    | succ m ihm =>
      rw [pow_succ', Perm.mul_apply]
      intro h; exact ihm ((res.hisInt_φ _).mp h)
  exact W.extractInsideCycleCore C hL hnodup hadj res houter0

end ExtractInsideCycle

/-! ### `splitAlongPath`: 2-Way Split Along Any Chord or Interior Simple Path -/

section SplitAlongPath

variable (W : WTriangulation V)

/-- Undirected path graph on a list `P : List V` (`(P[k], P[k+1])` for `k + 1 < P.length`). -/
def pathGraph (P : List V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ (k : ℕ) (hk : k + 1 < P.length),
    (u = P.get ⟨k, by omega⟩ ∧ v = P.get ⟨k + 1, hk⟩) ∨
    (u = P.get ⟨k + 1, hk⟩ ∧ v = P.get ⟨k, by omega⟩)
  symm := ⟨fun _ _ ⟨hne, k, hk, h⟩ =>
    ⟨hne.symm, k, hk, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma pathGraph_adj_iff {P : List V} (hP : P.Nodup) (u v : V) :
    (pathGraph P).Adj u v ↔
      ∃ (k : ℕ) (hk : k + 1 < P.length),
        (u = P.get ⟨k, by omega⟩ ∧ v = P.get ⟨k + 1, hk⟩) ∨
        (u = P.get ⟨k + 1, hk⟩ ∧ v = P.get ⟨k, by omega⟩) := by
  constructor
  · exact fun h => h.2
  · rintro ⟨k, hk, h⟩
    refine ⟨?_, k, hk, h⟩
    have hne : P.get ⟨k, by omega⟩ ≠ P.get ⟨k + 1, hk⟩ := fun heq => by
      have h1 := congrArg Fin.val ((List.nodup_iff_injective_get.mp hP) heq)
      dsimp at h1; omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm

/-- Packaged result of splitting `W` along two simple CCW cycles `C_1`, `C_2` that share an
interior simple path `P` (or chord) and partition `W.outerCycle` into two complementary arcs. -/
structure PathSplitResult
    (P : List V) (C1 C2 : List V) where
  W1 : WTriangulation V
  W2 : WTriangulation V
  hW1_outer : W1.outerCycle = C1
  hW2_outer : W2.outerCycle = C2
  hW1_le : W1.G ≤ W.G
  hW2_le : W2.G ≤ W.G
  hsup : W1.G ⊔ W2.G = W.G
  hinf : W1.G ⊓ W2.G = pathGraph P
  hverts_union : W1.verts ∪ W2.verts = W.verts
  hverts_inter : W1.verts ∩ W2.verts = P.toFinset
  hfaces_disj : Disjoint W1.innerFaces W2.innerFaces
  hfaces_union : W1.innerFaces ∪ W2.innerFaces = W.innerFaces
  hW1_lt : W1.numEdges < W.numEdges
  hW2_lt : W2.numEdges < W.numEdges

/-- **General Two-Cycle Partition Theorem (`splitAlongTwoCycles`)**:
Given `C1` and `C2` extracted via `extractInsideCycle` (giving `ex1`, `ex2`) partitioning
`W.outerCycle` and sharing `P`, produces a complete `PathSplitResult`. -/
def WTriangulation.splitAlongTwoCycles
    (P : List V)
    {C1 C2 : List V} {hL1 : 3 ≤ C1.length} {hL2 : 3 ≤ C2.length}
    {hn1 : C1.Nodup} {hn2 : C2.Nodup}
    {ha1 : ∀ i : Fin C1.length, W.G.Adj (C1.get i) (C1.get (cycNext hL1 i))}
    {ha2 : ∀ i : Fin C2.length, W.G.Adj (C2.get i) (C2.get (cycNext hL2 i))}
    (ex1 : ExtractCycleResult W C1 hL1 hn1 ha1)
    (ex2 : ExtractCycleResult W C2 hL2 hn2 ha2)
    (hC1_fwd : ∀ i : Fin C1.length,
      (∃ j : Fin W.outerCycle.length, (C1.get i, C1.get (cycNext hL1 i)) = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j))) ∨
      (∃ k : Fin C2.length, (C1.get i, C1.get (cycNext hL1 i)) = (C2.get (cycNext hL2 k), C2.get k)))
    (hC2_fwd : ∀ k : Fin C2.length,
      (∃ j : Fin W.outerCycle.length, (C2.get k, C2.get (cycNext hL2 k)) = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j))) ∨
      (∃ i : Fin C1.length, (C2.get k, C2.get (cycNext hL2 k)) = (C1.get (cycNext hL1 i), C1.get i)))
    (houter_cover : ∀ j : Fin W.outerCycle.length,
      (∃ i : Fin C1.length, (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) = (C1.get i, C1.get (cycNext hL1 i))) ∨
      (∃ k : Fin C2.length, (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) = (C2.get k, C2.get (cycNext hL2 k))))
    (hC1_no_outer_CW : ∀ (i : Fin C1.length) (j : Fin W.outerCycle.length),
      (C1.get i, C1.get (cycNext hL1 i)) ≠ (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j))
    (hC2_no_outer_CW : ∀ (k : Fin C2.length) (j : Fin W.outerCycle.length),
      (C2.get k, C2.get (cycNext hL2 k)) ≠ (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j))
    (hC1_C2_no_same : ∀ (i : Fin C1.length) (k : Fin C2.length),
      (C1.get i, C1.get (cycNext hL1 i)) ≠ (C2.get k, C2.get (cycNext hL2 k)))
    (hC1_has_outer : ∃ (i : Fin C1.length) (j : Fin W.outerCycle.length),
      (C1.get i, C1.get (cycNext hL1 i)) = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)))
    (hC2_has_outer : ∃ (k : Fin C2.length) (j : Fin W.outerCycle.length),
      (C2.get k, C2.get (cycNext hL2 k)) = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)))
    (hC_inter_verts : C1.toFinset ∩ C2.toFinset = P.toFinset)
    (hC_inter_graph : cycleGraph C1 hL1 ⊓ cycleGraph C2 hL2 = pathGraph P) :
    PathSplitResult W P C1 C2 := by
  let Q : GraphDart W.G → Prop := fun d => ¬ ex1.res.isIntDart d ∧ ¬ W.isOuterDart d
  have hQ_eq : ∀ d : GraphDart W.G, Q d ↔ ex2.res.isIntDart d := by
    apply ex2.res.isIntDart_unique Q
    · intro d; simp only [Q, ex1.res.hisInt_φ, W.isOuterDart_φ]
    · intro d hoff2
      by_cases hon1_fwd : ∃ i : Fin C1.length, d.1 = (C1.get i, C1.get (cycNext hL1 i))
      · rcases hon1_fwd with ⟨i, hi⟩
        have hd_int1 : ex1.res.isIntDart d := by
          have hdeq : d = ⟨(C1.get i, C1.get (cycNext hL1 i)), ha1 i⟩ := Subtype.ext hi
          rw [hdeq]; exact ex1.res.hisInt_cyc_fwd i
        rcases hC1_fwd i with ⟨j, hj⟩ | ⟨k, hk⟩
        · have hα_out : W.isOuterDart (dartAlpha W.G d) := by
            refine ⟨j, Subtype.ext ?_⟩
            change (d.1.2, d.1.1) = _
            have h1 := hi.trans hj
            exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
          simp only [Q, hd_int1, hα_out, not_true_eq_false, false_and, and_false]
        · exact ((hoff2 k).2 (hi.trans hk)).elim
      · by_cases hon1_bwd : ∃ i : Fin C1.length, d.1 = (C1.get (cycNext hL1 i), C1.get i)
        · rcases hon1_bwd with ⟨i, hi⟩
          have hα_int1 : ex1.res.isIntDart (dartAlpha W.G d) := by
            have hdeq : dartAlpha W.G d = ⟨(C1.get i, C1.get (cycNext hL1 i)), ha1 i⟩ :=
              Subtype.ext (Prod.ext (congrArg Prod.snd hi) (congrArg Prod.fst hi))
            rw [hdeq]; exact ex1.res.hisInt_cyc_fwd i
          rcases hC1_fwd i with ⟨j, hj⟩ | ⟨k, hk⟩
          · have hd_out : W.isOuterDart d := by
              refine ⟨j, Subtype.ext ?_⟩
              have h1 : (C1.get (cycNext hL1 i), C1.get i) =
                  (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) :=
                Prod.ext (congrArg Prod.snd hj) (congrArg Prod.fst hj)
              exact hi.trans h1
            simp only [Q, hα_int1, hd_out, not_true_eq_false, false_and, and_false]
          · have h1 : d.1 = (C2.get k, C2.get (cycNext hL2 k)) :=
              hi.trans (Prod.ext (congrArg Prod.snd hk) (congrArg Prod.fst hk))
            exact ((hoff2 k).1 h1).elim
        · have hoff1 : ∀ i : Fin C1.length,
              d.1 ≠ (C1.get i, C1.get (cycNext hL1 i)) ∧ d.1 ≠ (C1.get (cycNext hL1 i), C1.get i) :=
            fun i => ⟨fun h => hon1_fwd ⟨i, h⟩, fun h => hon1_bwd ⟨i, h⟩⟩
          have hnot_out_d : ¬ W.isOuterDart d := by
            rintro ⟨j, hj⟩
            have hdval : d.1 = (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) :=
              congrArg Subtype.val hj
            rcases houter_cover j with ⟨i, hi⟩ | ⟨k, hk⟩
            · exact (hoff1 i).2 (hdval.trans (Prod.ext (congrArg Prod.snd hi) (congrArg Prod.fst hi)))
            · exact (hoff2 k).2 (hdval.trans (Prod.ext (congrArg Prod.snd hk) (congrArg Prod.fst hk)))
          have hnot_out_α : ¬ W.isOuterDart (dartAlpha W.G d) := by
            rintro ⟨j, hj⟩
            have hαval : (d.1.2, d.1.1) = (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) :=
              congrArg Subtype.val hj
            have hdval : d.1 = (W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)) :=
              Prod.ext (congrArg Prod.snd hαval) (congrArg Prod.fst hαval)
            rcases houter_cover j with ⟨i, hi⟩ | ⟨k, hk⟩
            · exact (hoff1 i).1 (hdval.trans hi)
            · exact (hoff2 k).1 (hdval.trans hk)
          simp only [Q, hnot_out_d, hnot_out_α, not_false_eq_true, and_true,
            ex1.res.hisInt_α_off d hoff1]
    · intro k
      let d : GraphDart W.G := ⟨(C2.get k, C2.get (cycNext hL2 k)), ha2 k⟩
      change ¬ ex1.res.isIntDart d ∧ ¬ W.isOuterDart d
      refine ⟨?_, ?_⟩
      · rcases hC2_fwd k with ⟨j, hj⟩ | ⟨i, hi⟩
        · have hoff1 : ∀ i : Fin C1.length,
              d.1 ≠ (C1.get i, C1.get (cycNext hL1 i)) ∧ d.1 ≠ (C1.get (cycNext hL1 i), C1.get i) := by
            intro i
            refine ⟨fun h => hC1_C2_no_same i k h.symm, fun h => ?_⟩
            have h1 : (C1.get i, C1.get (cycNext hL1 i)) =
                (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) :=
              Prod.ext (congrArg Prod.snd (h.symm.trans hj)) (congrArg Prod.fst (h.symm.trans hj))
            exact hC1_no_outer_CW i j h1
          rw [← ex1.res.hisInt_α_off d hoff1]
          have hα_out : W.isOuterDart (dartAlpha W.G d) :=
            ⟨j, Subtype.ext (Prod.ext (congrArg Prod.snd hj) (congrArg Prod.fst hj))⟩
          exact ex1.houter_ext _ hα_out
        · have hdeq : d = ⟨(C1.get (cycNext hL1 i), C1.get i), (W.G.adj_comm _ _).mp (ha1 i)⟩ :=
            Subtype.ext hi
          rw [hdeq]; exact ex1.res.hisInt_cyc_bwd i
      · rintro ⟨j, hj⟩
        exact hC2_no_outer_CW k j (congrArg Subtype.val hj)
    · intro k
      let d : GraphDart W.G := ⟨(C2.get (cycNext hL2 k), C2.get k), (W.G.adj_comm _ _).mp (ha2 k)⟩
      change ¬ (¬ ex1.res.isIntDart d ∧ ¬ W.isOuterDart d)
      rcases hC2_fwd k with ⟨j, hj⟩ | ⟨i, hi⟩
      · have hd_out : W.isOuterDart d :=
          ⟨j, Subtype.ext (Prod.ext (congrArg Prod.snd hj) (congrArg Prod.fst hj))⟩
        exact fun h => h.2 hd_out
      · have hd_int1 : ex1.res.isIntDart d := by
          have hdeq : d = ⟨(C1.get i, C1.get (cycNext hL1 i)), ha1 i⟩ :=
            Subtype.ext (Prod.ext (congrArg Prod.snd hi) (congrArg Prod.fst hi))
          rw [hdeq]; exact ex1.res.hisInt_cyc_fwd i
        exact fun h => h.1 hd_int1
  have hG2_le_ext1 : ex2.res.G_int ≤ ex1.res.G_ext := by
    intro u v huv
    rw [ex1.res.hG_ext_adj_iff]
    rcases (ex2.res.hG_int_adj_iff u v).mp huv with ⟨h, h2⟩ | ⟨k, rfl, rfl⟩
    · exact Or.inl ⟨h, ((hQ_eq _).mpr h2).1⟩
    · rcases hC2_fwd k with ⟨j, hj⟩ | ⟨i, hi⟩
      · refine Or.inl ⟨(W.G.adj_comm _ _).mp (ha2 k), ?_⟩
        have hdeq : (⟨(C2.get (cycNext hL2 k), C2.get k), (W.G.adj_comm _ _).mp (ha2 k)⟩ : GraphDart W.G) =
            W.outerDartCW j :=
          Subtype.ext (Prod.ext (congrArg Prod.snd hj) (congrArg Prod.fst hj))
        rw [hdeq]; exact ex1.houter_ext _ ⟨j, rfl⟩
      · exact Or.inr ⟨i, congrArg Prod.snd hi, congrArg Prod.fst hi⟩
  have hG1_le_ext2 : ex1.res.G_int ≤ ex2.res.G_ext := by
    intro u v huv
    rw [ex2.res.hG_ext_adj_iff]
    rcases (ex1.res.hG_int_adj_iff u v).mp huv with ⟨h, h1⟩ | ⟨i, rfl, rfl⟩
    · exact Or.inl ⟨h, fun h2 => ((hQ_eq _).mpr h2).1 h1⟩
    · rcases hC1_fwd i with ⟨j, hj⟩ | ⟨k, hk⟩
      · refine Or.inl ⟨(W.G.adj_comm _ _).mp (ha1 i), ?_⟩
        have hdeq : (⟨(C1.get (cycNext hL1 i), C1.get i), (W.G.adj_comm _ _).mp (ha1 i)⟩ : GraphDart W.G) =
            W.outerDartCW j :=
          Subtype.ext (Prod.ext (congrArg Prod.snd hj) (congrArg Prod.fst hj))
        rw [hdeq]; exact ex2.houter_ext _ ⟨j, rfl⟩
      · exact Or.inr ⟨k, congrArg Prod.snd hk, congrArg Prod.fst hk⟩
  have hsup : ex1.W_in.G ⊔ ex2.W_in.G = W.G := by
    apply le_antisymm (sup_le ex1.hle ex2.hle)
    intro u v huv
    change ex1.W_in.G.Adj u v ∨ ex2.W_in.G.Adj u v
    rw [ex1.hW_in_G, ex2.hW_in_G, ex1.res.hG_int_adj_iff, ex2.res.hG_int_adj_iff]
    let d1 : GraphDart W.G := ⟨(u, v), huv⟩
    by_cases h1 : ex1.res.isIntDart d1
    · exact Or.inl (Or.inl ⟨huv, h1⟩)
    · by_cases ho1 : W.isOuterDart d1
      · rcases ho1 with ⟨j, hj⟩
        have hval : (u, v) = (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j) :=
          congrArg Subtype.val hj
        rcases houter_cover j with ⟨i, hi⟩ | ⟨k, hk⟩
        · exact Or.inl (Or.inr ⟨i, (congrArg Prod.fst hval).trans (congrArg Prod.snd hi),
            (congrArg Prod.snd hval).trans (congrArg Prod.fst hi)⟩)
        · exact Or.inr (Or.inr ⟨k, (congrArg Prod.fst hval).trans (congrArg Prod.snd hk),
            (congrArg Prod.snd hval).trans (congrArg Prod.fst hk)⟩)
      · exact Or.inr (Or.inl ⟨huv, (hQ_eq d1).mp ⟨h1, ho1⟩⟩)
  have hinf : ex1.W_in.G ⊓ ex2.W_in.G = pathGraph P := by
    rw [← hC_inter_graph]
    ext u v
    change (ex1.W_in.G.Adj u v ∧ ex2.W_in.G.Adj u v) ↔
      ((cycleGraph C1 hL1).Adj u v ∧ (cycleGraph C2 hL2).Adj u v)
    rw [ex1.hW_in_G, ex2.hW_in_G]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ex1.res.hinf ▸ ⟨h1, hG2_le_ext1 h2⟩, ex2.res.hinf ▸ ⟨h2, hG1_le_ext2 h1⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(ex1.res.hinf ▸ h1).1, (ex2.res.hinf ▸ h2).1⟩
  have hverts_union : ex1.W_in.verts ∪ ex2.W_in.verts = W.verts := by
    apply Finset.Subset.antisymm (Finset.union_subset ex1.hverts_sub ex2.hverts_sub)
    intro v hv
    rw [← W.hact] at hv
    classical
    simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨w, hvw⟩
    rw [← hsup] at hvw
    rcases hvw with h1 | h2
    · exact Finset.mem_union_left _ (ex1.W_in.hsupp h1).1
    · exact Finset.mem_union_right _ (ex2.W_in.hsupp h2).1
  have hverts_inter : ex1.W_in.verts ∩ ex2.W_in.verts = P.toFinset := by
    rw [← hC_inter_verts]
    apply Finset.Subset.antisymm
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
      rw [ex1.hW_in_verts] at hv1
      rw [ex2.hW_in_verts] at hv2
      have hact_mono : ∀ {G1 G2 : SimpleGraph V}, G1 ≤ G2 →
          GenusZeroMap.activeVerts G1 ⊆ GenusZeroMap.activeVerts G2 := by
        classical
        intro G1 G2 hle x hx
        simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨w, hxw⟩; exact ⟨w, hle hxw⟩
      have hC1 : v ∈ C1.toFinset := by
        rw [← ex1.res.hverts_inter]
        exact Finset.mem_inter.mpr ⟨hv1, hact_mono hG2_le_ext1 hv2⟩
      have hC2 : v ∈ C2.toFinset := by
        rw [← ex2.res.hverts_inter]
        exact Finset.mem_inter.mpr ⟨hv2, hact_mono hG1_le_ext2 hv1⟩
      exact Finset.mem_inter.mpr ⟨hC1, hC2⟩
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · have := ex1.W_in.outerCycle_subset_verts; rw [ex1.hW_in_outer] at this; exact this h1
      · have := ex2.W_in.outerCycle_subset_verts; rw [ex2.hW_in_outer] at this; exact this h2
  have hW1_lt : ex1.W_in.numEdges < W.numEdges := by
    rcases hC2_has_outer with ⟨k, j, hkj⟩
    apply ex1.hlt_of_ext_edge (W.outerCycle.get j) (W.outerCycle.get (cycNext W.houter_len j)) (W.houter_adj j)
    rw [ex1.hW_in_G, ex1.res.hG_int_adj_iff]
    rintro (⟨_, h1⟩ | ⟨i, h1, h2⟩)
    · have hd_eq : (⟨(W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)), W.houter_adj j⟩ : GraphDart W.G) =
          ⟨(C2.get k, C2.get (cycNext hL2 k)), ha2 k⟩ := Subtype.ext hkj.symm
      have h2_int : ex2.res.isIntDart ⟨(W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)), W.houter_adj j⟩ := by
        rw [hd_eq]; exact ex2.res.hisInt_cyc_fwd k
      exact ((hQ_eq _).mpr h2_int).1 h1
    · exact hC1_no_outer_CW i j (Prod.ext h2.symm h1.symm)
  have hW2_lt : ex2.W_in.numEdges < W.numEdges := by
    rcases hC1_has_outer with ⟨i, j, hij⟩
    apply ex2.hlt_of_ext_edge (W.outerCycle.get j) (W.outerCycle.get (cycNext W.houter_len j)) (W.houter_adj j)
    rw [ex2.hW_in_G, ex2.res.hG_int_adj_iff]
    rintro (⟨_, h1⟩ | ⟨k, h1, h2⟩)
    · have hd_eq : (⟨(W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)), W.houter_adj j⟩ : GraphDart W.G) =
          ⟨(C1.get i, C1.get (cycNext hL1 i)), ha1 i⟩ := Subtype.ext hij.symm
      have h1_int : ex1.res.isIntDart ⟨(W.outerCycle.get j, W.outerCycle.get (cycNext W.houter_len j)), W.houter_adj j⟩ := by
        rw [hd_eq]; exact ex1.res.hisInt_cyc_fwd i
      exact ((hQ_eq _).mpr h1).1 h1_int
    · exact hC2_no_outer_CW k j (Prod.ext h2.symm h1.symm)
  have hfaces_disj : Disjoint ex1.W_in.innerFaces ex2.W_in.innerFaces := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨x, y, z, hxy, hxz, hyz, ht_eq⟩ := Finset.card_eq_three.mp t.2
    have hmem : ∀ u, u ∈ t.1 ↔ u = x ∨ u = y ∨ u = z := fun u => by rw [ht_eq]; simp
    have hxy1 : ex1.W_in.G.Adj x y := ex1.W_in.innerFace_edges ht1 x ((hmem x).mpr (Or.inl rfl)) y ((hmem y).mpr (Or.inr (Or.inl rfl))) hxy
    have hyz1 : ex1.W_in.G.Adj y z := ex1.W_in.innerFace_edges ht1 y ((hmem y).mpr (Or.inr (Or.inl rfl))) z ((hmem z).mpr (Or.inr (Or.inr rfl))) hyz
    have hzx1 : ex1.W_in.G.Adj z x := ex1.W_in.innerFace_edges ht1 z ((hmem z).mpr (Or.inr (Or.inr rfl))) x ((hmem x).mpr (Or.inl rfl)) hxz.symm
    have hxy2 : ex2.W_in.G.Adj x y := ex2.W_in.innerFace_edges ht2 x ((hmem x).mpr (Or.inl rfl)) y ((hmem y).mpr (Or.inr (Or.inl rfl))) hxy
    have hyz2 : ex2.W_in.G.Adj y z := ex2.W_in.innerFace_edges ht2 y ((hmem y).mpr (Or.inr (Or.inl rfl))) z ((hmem z).mpr (Or.inr (Or.inr rfl))) hyz
    have hzx2 : ex2.W_in.G.Adj z x := ex2.W_in.innerFace_edges ht2 z ((hmem z).mpr (Or.inr (Or.inr rfl))) x ((hmem x).mpr (Or.inl rfl)) hxz.symm
    have hC1_adj : ∀ u v, ex1.W_in.G.Adj u v → ex2.W_in.G.Adj u v → (cycleGraph C1 hL1).Adj u v := by
      intro u v h1 h2
      rw [ex1.hW_in_G] at h1; rw [ex2.hW_in_G] at h2
      exact ex1.res.hinf ▸ ⟨h1, hG2_le_ext1 h2⟩
    have hC2_adj : ∀ u v, ex1.W_in.G.Adj u v → ex2.W_in.G.Adj u v → (cycleGraph C2 hL2).Adj u v := by
      intro u v h1 h2
      rw [ex1.hW_in_G] at h1; rw [ex2.hW_in_G] at h2
      exact ex2.res.hinf ▸ ⟨h2, hG1_le_ext2 h1⟩
    have ht_C1 : t.1 = ex1.W_in.outerCycle.toFinset := by
      rw [ht_eq, ex1.hW_in_outer]
      exact cycleGraph_triangle_eq_toFinset hn1 (hC1_adj _ _ hxy1 hxy2) (hC1_adj _ _ hyz1 hyz2) (hC1_adj _ _ hzx1 hzx2)
    have ht_C2 : t.1 = ex2.W_in.outerCycle.toFinset := by
      rw [ht_eq, ex2.hW_in_outer]
      exact cycleGraph_triangle_eq_toFinset hn2 (hC2_adj _ _ hxy1 hxy2) (hC2_adj _ _ hyz1 hyz2) (hC2_adj _ _ hzx1 hzx2)
    have hle1 : ex1.W_in.numEdges ≤ 3 := by
      by_contra hgt; push Not at hgt
      exact ex1.W_in.outerCycle_not_innerFace_of_gt_three hgt t ht1 ht_C1
    have hle2 : ex2.W_in.numEdges ≤ 3 := by
      by_contra hgt; push Not at hgt
      exact ex2.W_in.outerCycle_not_innerFace_of_gt_three hgt t ht2 ht_C2
    classical
    let triEdges : Finset (Sym2 V) := {s(x, y), s(y, z), s(z, x)}
    have htri_card : triEdges.card = 3 := by
      have h1 : s(x, y) ∉ ({s(y, z), s(z, x)} : Finset (Sym2 V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩))
        · exact hxy h1
        · exact hxz h1
        · exact hxz h1
        · exact hyz h2
      have h2 : s(y, z) ≠ s(z, x) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hyz h1
        · exact hxy h1.symm
      rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
    have hsub1 : triEdges ⊆ ex1.W_in.G.edgeFinset := by
      intro e he
      simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr (by assumption)
    have hsub2 : triEdges ⊆ ex2.W_in.G.edgeFinset := by
      intro e he
      simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr (by assumption)
    have hc1 : ex1.W_in.G.edgeFinset.card ≤ 3 := by unfold WTriangulation.numEdges at hle1; convert hle1
    have hc2 : ex2.W_in.G.edgeFinset.card ≤ 3 := by unfold WTriangulation.numEdges at hle2; convert hle2
    have heq1 : triEdges = ex1.W_in.G.edgeFinset := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have heq2 : triEdges = ex2.W_in.G.edgeFinset := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    have hGeq : ex1.W_in.G = ex2.W_in.G := by
      ext u v
      have := Finset.ext_iff.mp (heq1.symm.trans heq2) s(u, v)
      simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using this
    have hW_eq : W.G = ex1.W_in.G := by rw [← hsup, ← hGeq, sup_idem]
    have hnum_eq : W.numEdges = ex1.W_in.numEdges := by
      unfold WTriangulation.numEdges; congr 1; simp [hW_eq]
    omega
  have hfaces_union : ex1.W_in.innerFaces ∪ ex2.W_in.innerFaces = W.innerFaces := by
    apply Finset.Subset.antisymm (Finset.union_subset ex1.hfaces_sub ex2.hfaces_sub)
    intro t ht
    rcases (W.mem_innerFaces_iff t).mp ht with ⟨d, hnd, rfl⟩
    by_cases h1 : ex1.res.isIntDart d
    · exact Finset.mem_union_left _ ((ex1.hfaces_iff _).mpr ⟨d, hnd, h1, rfl⟩)
    · exact Finset.mem_union_right _ ((ex2.hfaces_iff _).mpr ⟨d, hnd, (hQ_eq d).mp ⟨h1, hnd⟩, rfl⟩)
  exact
    { W1 := ex1.W_in
      W2 := ex2.W_in
      hW1_outer := ex1.hW_in_outer
      hW2_outer := ex2.hW_in_outer
      hW1_le := ex1.hle
      hW2_le := ex2.hle
      hsup := hsup
      hinf := hinf
      hverts_union := hverts_union
      hverts_inter := hverts_inter
      hfaces_disj := hfaces_disj
      hfaces_union := hfaces_union
      hW1_lt := hW1_lt
      hW2_lt := hW2_lt }

end SplitAlongPath

end WTriangulationDef

end

end OuterplanarPartition
