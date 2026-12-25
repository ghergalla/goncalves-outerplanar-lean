import OuterplanarPartition.WTriangulationOps

/-!
# Combinatorial Map Layer for Daniel Gonçalves's Theorem

This module completes the combinatorial map foundation (Module 2) by re-exporting `GenusZeroMap`,
`PlanarTriangulation`, `WTriangulation`, `splitAlongPath`, `splitAlongChord`, and
`peelOuterVertexFan`, and adding:
1. `WTriangulation.rotateOuter`: rotating the outer cycle of a `WTriangulation` without changing
   its vertices, graph, embedding, `numEdges`, or `innerFaces`.
2. `IsThreeBoundary`: Gonçalves's chordless 3-boundary `(a_path, b_path, c_path)` with normalized
   `W.outerCycle = a_path.dropLast ++ b_path.dropLast ++ c_path.dropLast`, plus index/adjacency
   helpers and the `K_3` base characterization.
3. `WTriangulation.innerSweep_reachable`: local interior neighbor walk around an outer vertex
   between `innerFaceLeftOf` of its two incident outer edges.
4. `WTriangulation.adjacentPath`: existence and chordlessness of Gonçalves's adjacent path
   `(d_1, ..., d_s)` (excluding trailing `a_1`) whenever `3 < W.numEdges` and no Case 1.1/1.2/1.3
   chord exists.
5. `case22_find_best_zw`: discrete Case 2.2 separation lemma finding `(z, w)` maximizing `z ≤ x`
   then minimizing `w ≥ y` with `(z, w) ≠ (x, y)` and proving `z ∈ {x, x - 1}`.
-/

namespace OuterplanarPartition

open Equiv SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### `WTriangulation.rotateOuter` -/

section RotateOuter

/-- Rotate `W.outerCycle` by `k` steps CCW, keeping `verts`, `G`, `emb`, `innerFaces`, and
`numEdges` completely unchanged. -/
def WTriangulation.rotateOuter (W : WTriangulation V) (k : ℕ) : WTriangulation V := by
  let n := W.outerCycle.length
  have hn : 3 ≤ n := W.houter_len
  let C : List V := (List.range n).map
    (fun m => W.outerCycle.get ⟨(k + m) % n, Nat.mod_lt _ (by omega)⟩)
  have hC_len : C.length = n := by simp [C]
  have hL : 3 ≤ C.length := by omega
  have hC_get : ∀ i : Fin C.length,
      C.get i = W.outerCycle.get ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩ := fun i => by
    simp [C, List.get_eq_getElem]
  have hidx_inj : ∀ a b : ℕ, a < n → b < n → (k + a) % n = (k + b) % n → a = b := by
    intro a b ha hb h
    let r := k % n
    have hr : r < n := Nat.mod_lt k (by omega)
    have h1 : (r + a) % n = (r + b) % n := by
      dsimp only [r]; rwa [Nat.mod_add_mod, Nat.mod_add_mod]
    by_cases hka : r + a < n <;> by_cases hkb : r + b < n
    · rw [Nat.mod_eq_of_lt hka, Nat.mod_eq_of_lt hkb] at h1; omega
    · rw [Nat.mod_eq_of_lt hka] at h1
      have : r + b = (r + b - n) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_of_lt hkb] at h1
      have : r + a = (r + a - n) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · have h1' : r + a = (r + a - n) + n := by omega
      have h2' : r + b = (r + b - n) + n := by omega
      rw [h1', h2', Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hC_nodup : C.Nodup := by
    unfold C
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    have hfin := (List.nodup_iff_injective_get.mp W.houter_nodup) hab
    exact hidx_inj a b ha hb (congrArg Fin.val hfin)
  have hC_next : ∀ i : Fin C.length,
      (⟨(k + (cycNext hL i).val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
      cycNext W.houter_len ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩ := fun i => by
    apply Fin.ext
    simp only [cycNext, hC_len]
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hC_prev : ∀ i : Fin C.length,
      (⟨(k + (cycPrev hL i).val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
      cycPrev W.houter_len ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩ := fun i => by
    apply Fin.ext
    simp only [cycPrev, hC_len]
    rw [Nat.add_mod_mod]
    have hi := i.isLt
    rw [show (k + i.val) % n + n - 1 = (k + i.val) % n + (n - 1) by omega, Nat.mod_add_mod]
    congr 1; omega
  have hC_adj : ∀ i : Fin C.length, W.G.Adj (C.get i) (C.get (cycNext hL i)) := fun i => by
    rw [hC_get, hC_get, hC_next]; exact W.houter_adj _
  have hC_toFinset : C.toFinset = W.outerCycle.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hmem := List.mem_toFinset.mp hx
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
      rw [hC_get]; exact List.mem_toFinset.mpr (List.get_mem _ _)
    · rw [List.toFinset_card_of_nodup hC_nodup, List.toFinset_card_of_nodup W.houter_nodup, hC_len]
  have hshift_surj : ∀ j : Fin n, ∃ i : Fin C.length, (k + i.val) % n = j.val := fun j => by
    let m := (j.val + n - k % n) % n
    refine ⟨⟨m, by rw [hC_len]; exact Nat.mod_lt _ (by omega)⟩, ?_⟩
    dsimp only [m]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod k]
    have hk : k % n < n := Nat.mod_lt k (by omega)
    have hj := j.isLt
    have : k % n + (j.val + n - k % n) = j.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hnot_iff : ∀ d : GraphDart W.G,
      (∀ i : Fin C.length, d.1 ≠ (C.get (cycNext hL i), C.get i)) ↔
      (∀ j : Fin n, d.1 ≠ (W.outerCycle.get (cycNext W.houter_len j), W.outerCycle.get j)) := by
    intro d; constructor
    · intro h j
      obtain ⟨i, hi⟩ := hshift_surj j
      have hj_eq : (⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := Fin.ext hi
      have := h i
      rw [hC_get, hC_get, hC_next, hj_eq] at this
      exact this
    · intro h i
      rw [hC_get, hC_get, hC_next]
      exact h ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩
  exact
    { verts := W.verts
      G := W.G
      hsupp := W.hsupp
      emb := W.emb
      hact := W.hact
      hconn := W.hconn
      outerCycle := C
      houter_len := hL
      houter_nodup := hC_nodup
      houter_adj := hC_adj
      houter_φ := fun i => by
        have h := W.houter_φ ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩
        have h1 : C.get i = W.outerCycle.get ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩ := hC_get i
        have h2 : C.get (cycNext hL i) =
            W.outerCycle.get (cycNext W.houter_len ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩) := by
          rw [hC_get, hC_next]
        have h3 : C.get (cycPrev hL i) =
            W.outerCycle.get (cycPrev W.houter_len ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩) := by
          rw [hC_get, hC_prev]
        have hd_eq : (⟨(C.get (cycNext hL i), C.get i), (W.G.adj_comm _ _).mp (hC_adj i)⟩ : GraphDart W.G) =
            ⟨(W.outerCycle.get (cycNext W.houter_len ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩),
              W.outerCycle.get ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩),
             (W.G.adj_comm _ _).mp (W.houter_adj _)⟩ := Subtype.ext (Prod.ext h2 h1)
        rw [hd_eq, h, h1, h3]
      hinner_tri := fun d hd => W.hinner_tri d ((hnot_iff d).mp hd)
      hno_sep3 := fun x y z hxy hyz hzx hne => by
        rw [hC_toFinset] at hne
        obtain ⟨d, hd, hv⟩ := W.hno_sep3 x y z hxy hyz hzx hne
        exact ⟨d, (hnot_iff d).mpr hd, hv⟩ }

lemma WTriangulation.rotateOuter_verts (W : WTriangulation V) (k : ℕ) :
    (W.rotateOuter k).verts = W.verts := rfl

lemma WTriangulation.rotateOuter_G (W : WTriangulation V) (k : ℕ) :
    (W.rotateOuter k).G = W.G := rfl

lemma WTriangulation.rotateOuter_numEdges (W : WTriangulation V) (k : ℕ) :
    (W.rotateOuter k).numEdges = W.numEdges := rfl

lemma WTriangulation.rotateOuter_outerCycle_length (W : WTriangulation V) (k : ℕ) :
    (W.rotateOuter k).outerCycle.length = W.outerCycle.length := by
  simp [WTriangulation.rotateOuter]

lemma WTriangulation.rotateOuter_outerCycle_getElem (W : WTriangulation V) (k m : ℕ)
    (hm : m < (W.rotateOuter k).outerCycle.length) :
    (W.rotateOuter k).outerCycle[m]'hm =
      W.outerCycle[(k + m) % W.outerCycle.length]'(Nat.mod_lt _ (by have := W.houter_len; omega)) := by
  simp [WTriangulation.rotateOuter]

lemma WTriangulation.rotateOuter_innerFaces (W : WTriangulation V) (k : ℕ) :
    (W.rotateOuter k).innerFaces = W.innerFaces := by
  ext tr
  rw [(W.rotateOuter k).mem_innerFaces_iff, W.mem_innerFaces_iff]
  have his_iff : ∀ d : GraphDart W.G, (W.rotateOuter k).isOuterDart d ↔ W.isOuterDart d := by
    intro d
    let n := W.outerCycle.length
    have hn : 3 ≤ n := W.houter_len
    have hlen : (W.rotateOuter k).outerCycle.length = n := W.rotateOuter_outerCycle_length k
    constructor
    · rintro ⟨i, hi⟩
      let j : Fin n := ⟨(k + i.val) % n, Nat.mod_lt _ (by omega)⟩
      refine ⟨j, Subtype.ext ?_⟩
      have hval := congrArg Subtype.val hi
      have h1 : (W.rotateOuter k).outerCycle.get i = W.outerCycle.get j := by
        simp only [List.get_eq_getElem, W.rotateOuter_outerCycle_getElem]; rfl
      have h2 : (W.rotateOuter k).outerCycle.get (cycNext (W.rotateOuter k).houter_len i) =
          W.outerCycle.get (cycNext W.houter_len j) := by
        simp only [List.get_eq_getElem, W.rotateOuter_outerCycle_getElem, cycNext, hlen, j]
        congr 1
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      exact hval.trans (Prod.ext h2 h1)
    · rintro ⟨j, hj⟩
      let m := (j.val + n - k % n) % n
      let i : Fin (W.rotateOuter k).outerCycle.length := ⟨m, by rw [hlen]; exact Nat.mod_lt _ (by omega)⟩
      have hkm : (k + m) % n = j.val := by
        dsimp only [m]; rw [Nat.add_mod_mod, ← Nat.mod_add_mod k]
        have hk : k % n < n := Nat.mod_lt k (by omega)
        have hjv := j.isLt
        have : k % n + (j.val + n - k % n) = j.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjv]
      refine ⟨i, Subtype.ext ?_⟩
      have hval := congrArg Subtype.val hj
      have h1 : (W.rotateOuter k).outerCycle.get i = W.outerCycle.get j := by
        simp only [List.get_eq_getElem, W.rotateOuter_outerCycle_getElem, i]
        congr 1
      have h2 : (W.rotateOuter k).outerCycle.get (cycNext (W.rotateOuter k).houter_len i) =
          W.outerCycle.get (cycNext W.houter_len j) := by
        simp only [List.get_eq_getElem, W.rotateOuter_outerCycle_getElem, cycNext, hlen, i]
        congr 1
        rw [Nat.add_mod_mod, show k + (m + 1) = (k + m) + 1 by omega,
          ← Nat.mod_add_mod (k + m), hkm]
      exact hval.trans (Prod.ext h2.symm h1.symm)
  constructor <;> rintro ⟨d, hnd, rfl⟩
  · exact ⟨d, fun h => hnd ((his_iff d).mpr h), rfl⟩
  · exact ⟨d, fun h => hnd ((his_iff d).mp h), rfl⟩

end RotateOuter

/-! ### 3-Boundaries of W-Triangulations -/

section ThreeBoundary

/-- Definition 3 (Gonçalves): `(a_path, b_path, c_path)` is a valid chordless 3-boundary of `W`,
normalized so `W.outerCycle = a_path.dropLast ++ b_path.dropLast ++ c_path.dropLast`. -/
structure IsThreeBoundary (W : WTriangulation V) (a_path b_path c_path : List V) : Prop where
  ha_len : 2 ≤ a_path.length
  hb_len : 2 ≤ b_path.length
  hc_len : 2 ≤ c_path.length
  hab_end : a_path[a_path.length - 1]'(by omega) = b_path[0]'(by omega)
  hbc_end : b_path[b_path.length - 1]'(by omega) = c_path[0]'(by omega)
  hca_end : c_path[c_path.length - 1]'(by omega) = a_path[0]'(by omega)
  houter : W.outerCycle = a_path.dropLast ++ b_path.dropLast ++ c_path.dropLast
  ha_chordless : ∀ (i j : ℕ) (hj : j < a_path.length) (_hab : i + 2 ≤ j),
    ¬ W.G.Adj (a_path[i]'(by omega)) (a_path[j]'hj)
  hb_chordless : ∀ (i j : ℕ) (hj : j < b_path.length) (_hab : i + 2 ≤ j),
    ¬ W.G.Adj (b_path[i]'(by omega)) (b_path[j]'hj)
  hc_chordless : ∀ (i j : ℕ) (hj : j < c_path.length) (_hab : i + 2 ≤ j),
    ¬ W.G.Adj (c_path[i]'(by omega)) (c_path[j]'hj)

namespace IsThreeBoundary

variable {W : WTriangulation V} {a_path b_path c_path : List V}
  (tb : IsThreeBoundary W a_path b_path c_path)

include tb

lemma outer_len :
    W.outerCycle.length = (a_path.length - 1) + (b_path.length - 1) + (c_path.length - 1) := by
  rw [tb.houter]; simp [List.length_append, List.length_dropLast]; omega

/-- Index of `a_path[i]` in `W.outerCycle` for `0 ≤ i < a_path.length`. -/
def idxA (i : ℕ) (hi : i < a_path.length) : Fin W.outerCycle.length :=
  ⟨i, by have := tb.outer_len; have := tb.hb_len; have := tb.hc_len; omega⟩

/-- Index of `b_path[j]` in `W.outerCycle` for `0 ≤ j < b_path.length`. -/
def idxB (j : ℕ) (hj : j < b_path.length) : Fin W.outerCycle.length :=
  ⟨(a_path.length - 1) + j, by have := tb.outer_len; have := tb.ha_len; have := tb.hc_len; omega⟩

/-- Index of `c_path[k]` in `W.outerCycle` for `0 ≤ k < c_path.length`. -/
def idxC (k : ℕ) (_hk : k < c_path.length) : Fin W.outerCycle.length :=
  ⟨((a_path.length - 1) + (b_path.length - 1) + k) % W.outerCycle.length,
    Nat.mod_lt _ (by have := tb.outer_len; have := tb.ha_len; have := tb.hb_len; have := tb.hc_len; omega)⟩

lemma get_idxA (i : ℕ) (hi : i < a_path.length) :
    W.outerCycle.get (tb.idxA i hi) = a_path[i]'hi := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len
  simp only [idxA, List.get_eq_getElem]
  conv_lhs => simp only [tb.houter]
  by_cases hlt : i < a_path.length - 1
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_dropLast]
  · have hi_eq : i = a_path.length - 1 := by omega
    rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_dropLast]
    simp_rw [show i - a_path.dropLast.length = 0 by simp; omega]
    rw [← tb.hab_end]
    simp_rw [show a_path.length - 1 = i by omega]

lemma get_idxB (j : ℕ) (hj : j < b_path.length) :
    W.outerCycle.get (tb.idxB j hj) = b_path[j]'hj := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len
  simp only [idxB, List.get_eq_getElem]
  conv_lhs => simp only [tb.houter]
  by_cases hlt : j < b_path.length - 1
  · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_dropLast]
    simp_rw [show a_path.length - 1 + j - a_path.dropLast.length = j by simp]
  · have hj_eq : j = b_path.length - 1 := by omega
    rw [List.getElem_append_right (by simp; omega), List.getElem_dropLast]
    simp_rw [show a_path.length - 1 + j - (a_path.dropLast ++ b_path.dropLast).length = 0 by simp; omega]
    rw [← tb.hbc_end]
    simp_rw [show b_path.length - 1 = j by omega]

lemma get_idxC (k : ℕ) (hk : k < c_path.length) :
    W.outerCycle.get (tb.idxC k hk) = c_path[k]'hk := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len
  have ho := tb.outer_len
  simp only [idxC, List.get_eq_getElem]
  by_cases hlt : k < c_path.length - 1
  · have hmod : (a_path.length - 1 + (b_path.length - 1) + k) % W.outerCycle.length =
        a_path.length - 1 + (b_path.length - 1) + k := Nat.mod_eq_of_lt (by omega)
    simp_rw [hmod]
    conv_lhs => simp only [tb.houter]
    rw [List.getElem_append_right (by simp), List.getElem_dropLast]
    simp_rw [show a_path.length - 1 + (b_path.length - 1) + k -
      (a_path.dropLast ++ b_path.dropLast).length = k by simp]
  · have hk_eq : k = c_path.length - 1 := by omega
    have hmod : (a_path.length - 1 + (b_path.length - 1) + k) % W.outerCycle.length = 0 := by
      rw [show a_path.length - 1 + (b_path.length - 1) + k = W.outerCycle.length by omega, Nat.mod_self]
    simp_rw [hmod]
    have h0 := tb.get_idxA 0 (by omega)
    simp only [idxA, List.get_eq_getElem] at h0
    rw [h0, ← tb.hca_end]
    simp_rw [show c_path.length - 1 = k by omega]

lemma cycNext_idxA (i : ℕ) (hi : i + 1 < a_path.length) :
    cycNext W.houter_len (tb.idxA i (by omega)) = tb.idxA (i + 1) hi := by
  apply Fin.ext; simp only [cycNext, idxA]
  have := tb.outer_len; have := tb.hb_len; have := tb.hc_len
  exact Nat.mod_eq_of_lt (by omega)

lemma cycNext_idxB (j : ℕ) (hj : j + 1 < b_path.length) :
    cycNext W.houter_len (tb.idxB j (by omega)) = tb.idxB (j + 1) hj := by
  apply Fin.ext; simp only [cycNext, idxB]
  have := tb.outer_len; have := tb.ha_len; have := tb.hc_len
  rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma cycNext_idxC (k : ℕ) (hk : k + 1 < c_path.length) :
    cycNext W.houter_len (tb.idxC k (by omega)) = tb.idxC (k + 1) hk := by
  apply Fin.ext; simp only [cycNext, idxC]
  rw [Nat.mod_add_mod, Nat.add_assoc]

lemma a_adj (i : ℕ) (hi : i + 1 < a_path.length) :
    W.G.Adj (a_path[i]'(by omega)) (a_path[i + 1]'hi) := by
  rw [← tb.get_idxA i (by omega), ← tb.get_idxA (i + 1) hi, ← tb.cycNext_idxA i hi]
  exact W.houter_adj _

lemma b_adj (j : ℕ) (hj : j + 1 < b_path.length) :
    W.G.Adj (b_path[j]'(by omega)) (b_path[j + 1]'hj) := by
  rw [← tb.get_idxB j (by omega), ← tb.get_idxB (j + 1) hj, ← tb.cycNext_idxB j hj]
  exact W.houter_adj _

lemma c_adj (k : ℕ) (hk : k + 1 < c_path.length) :
    W.G.Adj (c_path[k]'(by omega)) (c_path[k + 1]'hk) := by
  rw [← tb.get_idxC k (by omega), ← tb.get_idxC (k + 1) hk, ← tb.cycNext_idxC k hk]
  exact W.houter_adj _

lemma a_nodup : a_path.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j h
  have h1 : W.outerCycle.get (tb.idxA i.val i.isLt) = W.outerCycle.get (tb.idxA j.val j.isLt) := by
    rw [tb.get_idxA, tb.get_idxA]; exact h
  have h2 := congrArg Fin.val ((List.nodup_iff_injective_get.mp W.houter_nodup) h1)
  exact Fin.ext h2

lemma b_nodup : b_path.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j h
  have h1 : W.outerCycle.get (tb.idxB i.val i.isLt) = W.outerCycle.get (tb.idxB j.val j.isLt) := by
    rw [tb.get_idxB, tb.get_idxB]; exact h
  have h2 := congrArg Fin.val ((List.nodup_iff_injective_get.mp W.houter_nodup) h1)
  simp only [idxB] at h2
  exact Fin.ext (by omega)

lemma c_nodup : c_path.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j h
  have h1 : W.outerCycle.get (tb.idxC i.val i.isLt) = W.outerCycle.get (tb.idxC j.val j.isLt) := by
    rw [tb.get_idxC, tb.get_idxC]; exact h
  have h2 := congrArg Fin.val ((List.nodup_iff_injective_get.mp W.houter_nodup) h1)
  simp only [idxC] at h2
  have ho := tb.outer_len; have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len
  have hi := i.isLt; have hj := j.isLt
  by_cases hi1 : i.val < c_path.length - 1 <;> by_cases hj1 : j.val < c_path.length - 1
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; exact Fin.ext (by omega)
  · have hm1 : (a_path.length - 1 + (b_path.length - 1) + i.val) % W.outerCycle.length =
        a_path.length - 1 + (b_path.length - 1) + i.val := Nat.mod_eq_of_lt (by omega)
    have hm2 : (a_path.length - 1 + (b_path.length - 1) + j.val) % W.outerCycle.length = 0 := by
      rw [show a_path.length - 1 + (b_path.length - 1) + j.val = W.outerCycle.length by omega, Nat.mod_self]
    rw [hm1, hm2] at h2; omega
  · have hm1 : (a_path.length - 1 + (b_path.length - 1) + i.val) % W.outerCycle.length = 0 := by
      rw [show a_path.length - 1 + (b_path.length - 1) + i.val = W.outerCycle.length by omega, Nat.mod_self]
    have hm2 : (a_path.length - 1 + (b_path.length - 1) + j.val) % W.outerCycle.length =
        a_path.length - 1 + (b_path.length - 1) + j.val := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at h2; omega
  · exact Fin.ext (by omega)

lemma a_mem_outer (i : ℕ) (hi : i < a_path.length) : a_path[i]'hi ∈ W.outerCycle := by
  rw [← tb.get_idxA i hi]; exact List.get_mem _ _

lemma b_mem_outer (j : ℕ) (hj : j < b_path.length) : b_path[j]'hj ∈ W.outerCycle := by
  rw [← tb.get_idxB j hj]; exact List.get_mem _ _

lemma c_mem_outer (k : ℕ) (hk : k < c_path.length) : c_path[k]'hk ∈ W.outerCycle := by
  rw [← tb.get_idxC k hk]; exact List.get_mem _ _

lemma outer_mem_iff (u : V) :
    u ∈ W.outerCycle ↔
      (∃ (i : ℕ) (hi : i < a_path.length), u = a_path[i]'hi) ∨
      (∃ (j : ℕ) (hj : j < b_path.length), u = b_path[j]'hj) ∨
      (∃ (k : ℕ) (hk : k < c_path.length), u = c_path[k]'hk) := by
  constructor
  · intro hu
    rw [tb.houter] at hu
    simp only [List.mem_append] at hu
    rcases hu with (ha | hb) | hc
    · left
      have ha' := List.mem_of_mem_dropLast ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha'
      exact ⟨i, hi, rfl⟩
    · right; left
      have hb' := List.mem_of_mem_dropLast hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb'
      exact ⟨j, hj, rfl⟩
    · right; right
      have hc' := List.mem_of_mem_dropLast hc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
      exact ⟨k, hk, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact tb.a_mem_outer i hi
    · exact tb.b_mem_outer j hj
    · exact tb.c_mem_outer k hk

lemma K3_threeBoundary (hm3 : W.numEdges = 3) :
    a_path.length = 2 ∧ b_path.length = 2 ∧ c_path.length = 2 ∧
    W.outerCycle = [a_path[0]'(by have := tb.ha_len; omega),
                    b_path[0]'(by have := tb.hb_len; omega),
                    c_path[0]'(by have := tb.hc_len; omega)] := by
  have hK3 := W.K3_props hm3
  have hlen3 : W.outerCycle.length = 3 := hK3.1
  have ho := tb.outer_len
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len
  have ha2 : a_path.length = 2 := by omega
  have hb2 : b_path.length = 2 := by omega
  have hc2 : c_path.length = 2 := by omega
  refine ⟨ha2, hb2, hc2, ?_⟩
  rw [tb.houter]
  match a_path, ha2, b_path, hb2, c_path, hc2 with
  | [a1, a2], _, [b1, b2], _, [c1, c2], _ => rfl

end IsThreeBoundary

/-- From a 4-connected `PlanarTriangulation T`, `W := T.toWTriangulation hno_sep` has 3-boundary
`[outerA, outerB], [outerB, outerC], [outerC, outerA]`. -/
lemma PlanarTriangulation.toWTriangulation_threeBoundary
    (T : PlanarTriangulation V)
    (hno_sep : ∀ x y z : V, ¬ T.IsSeparating3Cycle x y z) :
    IsThreeBoundary (T.toWTriangulation hno_sep) [T.outerA, T.outerB] [T.outerB, T.outerC] [T.outerC, T.outerA] := by
  refine
    { ha_len := by simp
      hb_len := by simp
      hc_len := by simp
      hab_end := rfl
      hbc_end := rfl
      hca_end := rfl
      houter := rfl
      ha_chordless := fun i j hj hab => by simp at hj; omega
      hb_chordless := fun i j hj hab => by simp at hj; omega
      hc_chordless := fun i j hj hab => by simp at hj; omega }

end ThreeBoundary

/-! ### Local Interior Neighbor Sweep & Gonçalves's Adjacent Path -/

section AdjacentPath

/-- Local interior sweep around an outer vertex `v = W.outerCycle.get iv`: when its two outer
neighbors `u_prev` and `u_next` are NOT adjacent in `W.G`, the vertices completing the two incident
inner faces `w_next` (on `(v, u_next)`) and `w_prev` (on `(u_prev, v)`) are reachable from each
other inside `restrictSet W.G {u | W.G.Adj v u ∧ u ≠ u_prev ∧ u ≠ u_next}`! -/
lemma WTriangulation.innerSweep_reachable (W : WTriangulation V)
    (iv : Fin W.outerCycle.length)
    (hne_w : (W.innerFaceLeftOf (W.houter_adj iv) (W.outerDartCCW_not_outer iv)).1 ≠
             W.outerCycle.get (cycPrev W.houter_len iv)) :
    let v := W.outerCycle.get iv
    let ip := cycPrev W.houter_len iv
    let inxt := cycNext W.houter_len iv
    let w_next := (W.innerFaceLeftOf (W.houter_adj iv) (W.outerDartCCW_not_outer iv)).1
    let w_prev := (W.innerFaceLeftOf (W.houter_adj ip) (W.outerDartCCW_not_outer ip)).1
    (restrictSet W.G {u | W.G.Adj v u ∧ u ≠ W.outerCycle.get ip ∧ u ≠ W.outerCycle.get inxt}).Reachable
      w_next w_prev := by
  intro v ip inxt w_next w_prev
  let d_start : GraphDart W.G := W.outerDartCW ip
  let d_end : GraphDart W.G := W.outerDartCCW iv
  have hd_start_val : d_start.1 = (v, W.outerCycle.get ip) := by
    change (W.outerCycle.get (cycNext W.houter_len ip), W.outerCycle.get ip) = _
    rw [cycNext_cycPrev]
  have hd_end_val : d_end.1 = (v, W.outerCycle.get inxt) := rfl
  have hd_start_src : d_start.1.1 = v := congrArg Prod.fst hd_start_val
  have hσ_start : W.emb.σ d_start = d_end := by
    have hφ := W.outer_φ_step iv
    change W.emb.σ⁻¹ (dartAlpha W.G (W.outerDartCW iv)) = d_start at hφ
    have hα : dartAlpha W.G (W.outerDartCW iv) = d_end := Subtype.ext rfl
    rw [hα] at hφ
    rw [← hφ, Perm.inv_def, Equiv.apply_symm_apply]
  classical
  have hex_per : ∃ n : ℕ, 0 < n ∧ (W.emb.σ⁻¹ ^ n) d_start = d_start := by
    have hfin := isOfFinOrder_of_finite W.emb.σ⁻¹
    refine ⟨orderOf W.emb.σ⁻¹, hfin.orderOf_pos, ?_⟩
    rw [pow_orderOf_eq_one]; rfl
  let deg := Nat.find hex_per
  have hdeg_pos : 0 < deg := (Nat.find_spec hex_per).1
  have hdeg_eq : (W.emb.σ⁻¹ ^ deg) d_start = d_start := (Nat.find_spec hex_per).2
  have hdeg_min : ∀ n : ℕ, 0 < n → n < deg → (W.emb.σ⁻¹ ^ n) d_start ≠ d_start := fun n hn hlt h =>
    Nat.find_min hex_per hlt ⟨hn, h⟩
  let fanDart : ℕ → GraphDart W.G := fun k => (W.emb.σ⁻¹ ^ k) d_start
  have hsrc : ∀ k : ℕ, (fanDart k).1.1 = v := fun k => by
    induction k with
    | zero => exact hd_start_src
    | succ m ihm =>
      change ((W.emb.σ⁻¹ ^ (m + 1)) d_start).1.1 = v
      rw [pow_succ', Perm.mul_apply, W.emb.σ_inv_fst]; exact ihm
  have h0 : fanDart 0 = d_start := rfl
  have hip_ne_inxt : ip ≠ inxt := by
    intro h
    have h1 := congrArg (cycNext W.houter_len) h
    rw [cycNext_cycPrev] at h1
    have hval := congrArg Fin.val h1
    simp only [cycNext, inxt] at hval
    have hn := W.houter_len; have hiv := iv.isLt
    by_cases ha : iv.val + 1 < W.outerCycle.length
    · rw [Nat.mod_eq_of_lt ha] at hval
      by_cases hb : iv.val + 1 + 1 < W.outerCycle.length
      · rw [Nat.mod_eq_of_lt hb] at hval; omega
      · have : iv.val + 1 + 1 = W.outerCycle.length := by omega
        rw [this, Nat.mod_self] at hval; omega
    · have : iv.val + 1 = W.outerCycle.length := by omega
      rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hu_ne : W.outerCycle.get ip ≠ W.outerCycle.get inxt := fun h =>
    hip_ne_inxt ((List.nodup_iff_injective_get.mp W.houter_nodup) h)
  have hne_d : d_start ≠ d_end := fun h =>
    hu_ne (congrArg Prod.snd (hd_start_val.symm.trans ((congrArg Subtype.val h).trans hd_end_val)))
  have hdeg_ge2 : 2 ≤ deg := by
    by_contra hlt; push Not at hlt
    have h1 : deg = 1 := by omega
    rw [h1, pow_one] at hdeg_eq
    have := congrArg W.emb.σ hdeg_eq
    rw [Perm.inv_def, Equiv.apply_symm_apply, hσ_start] at this
    exact hne_d this
  let t := deg - 1
  have ht_pos : 1 ≤ t := by omega
  have ht_eq : fanDart t = d_end := by
    apply W.emb.σ⁻¹.injective
    have h1 : W.emb.σ⁻¹ (fanDart t) = (W.emb.σ⁻¹ ^ deg) d_start := by
      change (W.emb.σ⁻¹ * W.emb.σ⁻¹ ^ t) d_start = (W.emb.σ⁻¹ ^ deg) d_start
      rw [← pow_succ', show t + 1 = deg by omega]
    rw [h1, hdeg_eq, ← hσ_start, Perm.inv_def, Equiv.symm_apply_apply]
  have hinj : ∀ a b : ℕ, a < deg → b < deg → fanDart a = fanDart b → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    have hpow : (W.emb.σ⁻¹ ^ (b - a)) d_start = d_start := by
      apply (W.emb.σ⁻¹ ^ a).injective
      change ((W.emb.σ⁻¹ ^ a) * (W.emb.σ⁻¹ ^ (b - a))) d_start = (W.emb.σ⁻¹ ^ a) d_start
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]; exact hab.symm
    exact hdeg_min (b - a) (by omega) (by omega) hpow
  have hα_not_out : ∀ k < t, ¬ W.isOuterDart (dartAlpha W.G (fanDart k)) := by
    intro k hk ⟨j, hj⟩
    have h1 : (dartAlpha W.G (fanDart k)).1.2 = v := hsrc k
    have h2 : (W.outerDartCW j).1.2 = W.outerCycle.get j := rfl
    have hj_eq : j = iv := (List.nodup_iff_injective_get.mp W.houter_nodup)
      (h2.symm.trans ((congrArg (fun u : GraphDart W.G => u.1.2) hj.symm).trans h1))
    subst hj_eq
    have hf_eq : fanDart k = d_end := by
      have := congrArg (dartAlpha W.G) hj; rw [dartAlpha_inv] at this; exact this
    have := hinj k t (by omega) (by omega) (hf_eq.trans ht_eq.symm)
    omega
  have hφ_step : ∀ k < t, W.emb.φ (dartAlpha W.G (fanDart k)) = fanDart (k + 1) := fun k _ => by
    change W.emb.σ⁻¹ (dartAlpha W.G (dartAlpha W.G (fanDart k))) = (W.emb.σ⁻¹ ^ (k + 1)) d_start
    rw [dartAlpha_inv, pow_succ', Perm.mul_apply]
  have hrim : ∀ k < t, W.G.Adj (fanDart k).1.2 (fanDart (k + 1)).1.2 := fun k hk => by
    let d := dartAlpha W.G (fanDart k)
    have hp := W.emb.triFace_props d (W.inner_tri_of_not_outer (hα_not_out k hk))
    have h20 := hp.2.2.2.2.2.1
    rw [hφ_step k hk] at h20
    exact (W.G.adj_comm _ _).mp h20
  -- Identify `fanDart (t - 1)` with `w_next`, which also forces `2 ≤ t` since `w_next ≠ u_prev`!
  have hw_next_eq : (fanDart (t - 1)).1.2 = w_next := by
    let d := dartAlpha W.G (fanDart (t - 1))
    have hφ1 : W.emb.φ d = d_end := by
      have := hφ_step (t - 1) (by omega)
      rwa [show t - 1 + 1 = t by omega, ht_eq] at this
    have hcard := W.inner_tri_of_not_outer (hα_not_out (t - 1) (by omega))
    have hp := W.emb.triFace_props d hcard
    have hφ2 := hp.2.2.2.2.2.2.2.1
    rw [hφ1] at hφ2
    have hwn : (W.emb.φ d_end).1 = (W.outerCycle.get inxt, w_next) :=
      (W.innerFaceLeftOf (W.houter_adj iv) (W.outerDartCCW_not_outer iv)).2.2.2.2.2.1
    exact (Prod.mk.inj (hφ2.symm.trans hwn)).2
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt; push Not at hlt
    have ht1 : t = 1 := by omega
    rw [ht1] at hw_next_eq
    exact hne_w (hw_next_eq.symm.trans (congrArg Prod.snd hd_start_val))
  have hw_prev_eq : (fanDart 1).1.2 = w_prev := by
    have h1 := hφ_step 0 (by omega)
    have hda0 : dartAlpha W.G (fanDart 0) = W.outerDartCCW ip := by
      apply Subtype.ext
      change ((d_start.1.2, d_start.1.1) : V × V) = (W.outerCycle.get ip, W.outerCycle.get (cycNext W.houter_len ip))
      rw [cycNext_cycPrev, hd_start_val]
    rw [hda0] at h1
    have hp : (W.emb.φ (W.outerDartCCW ip)).1 = (W.outerCycle.get (cycNext W.houter_len ip), w_prev) :=
      (W.innerFaceLeftOf (W.houter_adj ip) (W.outerDartCCW_not_outer ip)).2.2.2.2.2.1
    rw [← h1]
    exact (Prod.mk.inj hp).2
  -- Every intermediate `1 ≤ k ≤ t - 1` lies in `S := {u | W.G.Adj v u ∧ u ≠ u_prev ∧ u ≠ u_next}`!
  let S : Set V := {u | W.G.Adj v u ∧ u ≠ W.outerCycle.get ip ∧ u ≠ W.outerCycle.get inxt}
  have hmemS : ∀ k : ℕ, 1 ≤ k → k ≤ t - 1 → (fanDart k).1.2 ∈ S := fun k hk1 hkt => by
    refine ⟨?_, ?_, ?_⟩
    · have h2 := (fanDart k).2; rwa [hsrc k] at h2
    · intro heq
      have hf : fanDart k = fanDart 0 :=
        Subtype.ext (Prod.ext ((hsrc k).trans (hsrc 0).symm) (heq.trans (congrArg Prod.snd hd_start_val).symm))
      have := hinj k 0 (by omega) (by omega) hf; omega
    · intro heq
      have hf : fanDart k = fanDart t := by
        rw [ht_eq]
        exact Subtype.ext (Prod.ext (hsrc k) heq)
      have := hinj k t (by omega) (by omega) hf; omega
  -- Inductively walk from `k = t - 1` down to `1` in `restrictSet W.G S`!
  have hwalk : ∀ m : ℕ, m ≤ t - 2 →
      (restrictSet W.G S).Reachable (fanDart (1 + m)).1.2 (fanDart 1).1.2 := by
    intro m; induction m with
    | zero => intro _; exact Reachable.rfl
    | succ r ihr =>
      intro hr
      have hstep : (restrictSet W.G S).Adj (fanDart (1 + r + 1)).1.2 (fanDart (1 + r)).1.2 :=
        ⟨(W.G.adj_comm _ _).mp (hrim (1 + r) (by omega)), hmemS (1 + r + 1) (by omega) (by omega),
          hmemS (1 + r) (by omega) (by omega)⟩
      exact hstep.reachable.trans (ihr (by omega))
  have hres := hwalk (t - 2) le_rfl
  rw [show 1 + (t - 2) = t - 1 by omega, hw_next_eq, hw_prev_eq] at hres
  exact hres

/-- Packaged properties of Gonçalves's adjacent path `d_path = [d_1, ..., d_s]`. -/
structure AdjacentPathResult (W : WTriangulation V) (a_path b_path c_path : List V)
    (tb : IsThreeBoundary W a_path b_path c_path) where
  d_path : List V
  hd_pos : 1 ≤ d_path.length
  hd_nodup : d_path.Nodup
  hd_start_b1 : W.G.Adj (b_path[0]'(by have := tb.hb_len; omega)) (d_path[0]'(by omega))
  hd_start_b2 : W.G.Adj (b_path[1]'(by have := tb.hb_len; omega)) (d_path[0]'(by omega))
  hd_start_face : ∃ tr ∈ W.innerFaces,
    tr.1 = {b_path[0]'(by have := tb.hb_len; omega),
            b_path[1]'(by have := tb.hb_len; omega),
            d_path[0]'(by omega)}
  hd_end_a1 : W.G.Adj (d_path[d_path.length - 1]'(by omega)) (a_path[0]'(by have := tb.ha_len; omega))
  hd_adj : ∀ (k : ℕ) (hk : k + 1 < d_path.length), W.G.Adj (d_path[k]'(by omega)) (d_path[k + 1]'hk)
  hd_not_outer : ∀ u ∈ d_path, u ∉ W.outerCycle
  hd_chordless : ∀ (i j : ℕ) (hj : j < d_path.length) (_hab : i + 2 ≤ j),
    ¬ W.G.Adj (d_path[i]'(by omega)) (d_path[j]'hj)
  hd_no_a1_chord : ∀ (k : ℕ) (hk : k + 1 < d_path.length),
    ¬ W.G.Adj (d_path[k]'(by omega)) (a_path[0]'(by have := tb.ha_len; omega))
  hd_has_a_nbr : ∀ (k : ℕ) (hk : k < d_path.length),
    ∃ (i : ℕ) (hi : i < a_path.length), 0 < i ∧ W.G.Adj (d_path[k]'hk) (a_path[i]'hi)

/-- Existence and chordlessness of Gonçalves's adjacent path `(d_1, ..., d_s)` whenever
`3 < W.numEdges` and `W` has no Case 1.1 (`a_1 b_j`), Case 1.2 (`a_i b_j`), or Case 1.3 (`a_i c_j`)
chords. -/
def WTriangulation.adjacentPath (W : WTriangulation V)
    {a_path b_path c_path : List V}
    (tb : IsThreeBoundary W a_path b_path c_path)
    (hm : 3 < W.numEdges)
    (hno11 : ∀ (j : ℕ) (hj : j + 1 < b_path.length), 0 < j →
      ¬ W.G.Adj (a_path[0]'(by have := tb.ha_len; omega)) (b_path[j]'(by omega)))
    (hno12 : ∀ (i j : ℕ) (hi : i + 1 < a_path.length) (hj : j < b_path.length), 0 < i → 0 < j →
      ¬ W.G.Adj (a_path[i]'(by omega)) (b_path[j]'hj))
    (hno13 : ∀ (i j : ℕ) (hi : i < a_path.length) (hj : j + 1 < c_path.length), 0 < i → 0 < j →
      ¬ W.G.Adj (a_path[i]'hi) (c_path[j]'(by omega))) :
    AdjacentPathResult W a_path b_path c_path tb := by
  have ha := tb.ha_len; have hb := tb.hb_len; have hc := tb.hc_len
  have ho := tb.outer_len
  let p := a_path.length
  let q := b_path.length
  let r := c_path.length
  let a1 := a_path[0]'(by omega)
  let b1 := b_path[0]'(by omega)
  let b2 := b_path[1]'(by omega)
  -- `W.outerCycle.length ≥ 4` (if `= 3`, then `K_3` would have `numEdges = 3`, contradicting `hm`!)
  -- Actually wait: even if `p = q = r = 2` (`outerCycle.length = 3`), `W` CAN have `numEdges > 3`
  -- (when there are interior vertices!). And in that case, `a1` is STILL NOT adjacent to `b2`?
  -- Wait: if `p = q = r = 2`, then `b2 = c1` IS adjacent to `a1`!
  -- WAIT A MINUTE! In `K_3` with interior vertices (`p = q = r = 2`), `W.G.Adj a1 c1` IS true,
  -- so `innerFaceLeftOf (b1, b2)` could NOT be `a1` (otherwise `{a1, b1, c1}` is an inner face,
  -- forcing `W = K_3` by `W.hno_sep3`? No, `{a1, b1, c1} = W.outerCycle.toFinset`!).
  -- Let's check directly: `d1 ≠ a1`!
  let ib0 := tb.idxB 0 (by omega)
  let d1_sub := W.innerFaceLeftOf (W.houter_adj ib0) (W.outerDartCCW_not_outer ib0)
  let d1 := d1_sub.1
  have hb1_eq : W.outerCycle.get ib0 = b1 := tb.get_idxB 0 (by omega)
  have hb2_eq : W.outerCycle.get (cycNext W.houter_len ib0) = b2 := by
    rw [tb.cycNext_idxB 0 (by omega)]; exact tb.get_idxB 1 (by omega)
  have hd1_b1 : W.G.Adj b1 d1 := by
    have h0 : W.G.Adj d1 (W.outerCycle.get ib0) := d1_sub.2.2.2.2.1
    rw [hb1_eq] at h0; exact (W.G.adj_comm _ _).mp h0
  have hd1_b2 : W.G.Adj b2 d1 := by
    have h0 : W.G.Adj (W.outerCycle.get (cycNext W.houter_len ib0)) d1 := d1_sub.2.2.2.1
    rwa [hb2_eq] at h0
  have hd1_face : ∃ tr ∈ W.innerFaces, tr.1 = {b1, b2, d1} := by
    refine ⟨_, d1_sub.2.2.2.2.2.2.2, ?_⟩
    change ({W.outerCycle.get ib0, W.outerCycle.get (cycNext W.houter_len ib0), d1} : Finset V) = {b1, b2, d1}
    rw [hb1_eq, hb2_eq]
  -- Prove `d1 ∉ W.outerCycle`!
  have hd1_ne_a1 : d1 ≠ a1 := by
    intro hda
    by_cases hL3 : W.outerCycle.length = 3
    · have ha2 : p = 2 := by omega
      have hb2' : q = 2 := by omega
      have hc2 : r = 2 := by omega
      have hφ1 : (W.emb.φ (W.outerDartCCW ib0)).1 = (b2, a1) := by
        have h0 : (W.emb.φ (W.outerDartCCW ib0)).1 = (W.outerCycle.get (cycNext W.houter_len ib0), d1) :=
          d1_sub.2.2.2.2.2.1
        rwa [hb2_eq, hda] at h0
      have hφ2 : (W.emb.φ (W.emb.φ (W.outerDartCCW ib0))).1 = (a1, b1) := by
        have h0 : (W.emb.φ (W.emb.φ (W.outerDartCCW ib0))).1 = (d1, W.outerCycle.get ib0) :=
          d1_sub.2.2.2.2.2.2.1
        rwa [hb1_eq, hda] at h0
      have hclosed : ∀ d : GraphDart W.G,
          d.1 ∈ ({(b1, b2), (b2, b1), (b2, a1), (a1, b2), (a1, b1), (b1, a1)} : Finset (V × V)) := by
        let S6 : Finset (V × V) := {(b1, b2), (b2, b1), (b2, a1), (a1, b2), (a1, b1), (b1, a1)}
        have houter_list : W.outerCycle = [a1, b1, b2] := by
          have hb2_c0 : b2 = c_path[0]'(by omega) := by
            rw [← tb.hbc_end]; simp_rw [show b_path.length - 1 = 1 by omega]; rfl
          rcases List.length_eq_two.mp ha2 with ⟨x0, x1, hA⟩
          rcases List.length_eq_two.mp hb2' with ⟨y0, y1, hB⟩
          rcases List.length_eq_two.mp hc2 with ⟨z0, z1, hC⟩
          have hx0 : x0 = a1 := by simp [a1, hA]
          have hy0 : y0 = b1 := by simp [b1, hB]
          have hz0 : z0 = b2 := by have := hb2_c0.symm; simpa [hC] using this
          rw [tb.houter, hA, hB, hC]
          simp [hx0, hy0, hz0]
        have hα_cl : ∀ d : GraphDart W.G, d.1 ∈ S6 → (dartAlpha W.G d).1 ∈ S6 := by
          intro d hd
          have hval : (dartAlpha W.G d).1 = (d.1.2, d.1.1) := rfl
          rw [hval]
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
          rcases hd with h | h | h | h | h | h <;> rw [h] <;> simp
        have hφ_cl : ∀ d : GraphDart W.G, d.1 ∈ S6 → (W.emb.φ d).1 ∈ S6 := by
          intro d hd
          have hφ_out0 : (W.emb.φ ⟨(W.outerCycle.get (cycNext W.houter_len ⟨0, by omega⟩),
              W.outerCycle.get ⟨0, by omega⟩), (W.G.adj_comm _ _).mp (W.houter_adj _)⟩).1 = (a1, b2) := by
            have := W.houter_φ ⟨0, by omega⟩
            simpa [houter_list, cycPrev] using this
          have hφ_out1 : (W.emb.φ ⟨(W.outerCycle.get (cycNext W.houter_len ⟨1, by omega⟩),
              W.outerCycle.get ⟨1, by omega⟩), (W.G.adj_comm _ _).mp (W.houter_adj _)⟩).1 = (b1, a1) := by
            have := W.houter_φ ⟨1, by omega⟩
            simpa [houter_list, cycPrev] using this
          have hφ_out2 : (W.emb.φ ⟨(W.outerCycle.get (cycNext W.houter_len ⟨2, by omega⟩),
              W.outerCycle.get ⟨2, by omega⟩), (W.G.adj_comm _ _).mp (W.houter_adj _)⟩).1 = (b2, b1) := by
            have := W.houter_φ ⟨2, by omega⟩
            simpa [houter_list, cycPrev] using this
          have hφ_in0 : (W.emb.φ (W.outerDartCCW ib0)).1 = (b2, a1) := hφ1
          have hφ_in1 : (W.emb.φ (W.emb.φ (W.outerDartCCW ib0))).1 = (a1, b1) := hφ2
          have hφ_in2 : (W.emb.φ (W.emb.φ (W.emb.φ (W.outerDartCCW ib0)))).1 = (b1, b2) := by
            rw [W.emb.φ_cube_eq_self _ (W.inner_tri_of_not_outer (W.outerDartCCW_not_outer ib0))]
            exact Prod.ext hb1_eq hb2_eq
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
          rcases hd with h | h | h | h | h | h
          · have hd_eq : d = W.outerDartCCW ib0 := Subtype.ext (h.trans (Prod.ext hb1_eq.symm hb2_eq.symm))
            rw [hd_eq, hφ_in0]; simp
          · have hd2 : d = ⟨(W.outerCycle.get (cycNext W.houter_len ⟨1, by omega⟩),
              W.outerCycle.get ⟨1, by omega⟩), (W.G.adj_comm _ _).mp (W.houter_adj _)⟩ := by
              apply Subtype.ext; simpa [houter_list, cycNext] using h
            rw [hd2, hφ_out1]; simp
          · have hd_eq : d = W.emb.φ (W.outerDartCCW ib0) := Subtype.ext (h.trans hφ_in0.symm)
            rw [hd_eq, hφ_in1]; simp
          · have hd2 : d = ⟨(W.outerCycle.get (cycNext W.houter_len ⟨2, by omega⟩),
              W.outerCycle.get ⟨2, by omega⟩), (W.G.adj_comm _ _).mp (W.houter_adj _)⟩ := by
              apply Subtype.ext; simpa [houter_list, cycNext] using h
            rw [hd2, hφ_out2]; simp
          · have hd_eq : d = W.emb.φ (W.emb.φ (W.outerDartCCW ib0)) := Subtype.ext (h.trans hφ_in1.symm)
            rw [hd_eq, hφ_in2]; simp
          · have hd2 : d = ⟨(W.outerCycle.get (cycNext W.houter_len ⟨0, by omega⟩),
              W.outerCycle.get ⟨0, by omega⟩), (W.G.adj_comm _ _).mp (W.houter_adj _)⟩ := by
              apply Subtype.ext; simpa [houter_list, cycNext] using h
            rw [hd2, hφ_out0]; simp
        have hσinv_cl : ∀ d : GraphDart W.G, d.1 ∈ S6 → (W.emb.σ⁻¹ d).1 ∈ S6 := fun d hd => by
          have : W.emb.σ⁻¹ d = W.emb.φ (dartAlpha W.G d) := by
            change W.emb.σ⁻¹ d = W.emb.σ⁻¹ (dartAlpha W.G (dartAlpha W.G d)); rw [dartAlpha_inv]
          rw [this]; exact hφ_cl _ (hα_cl d hd)
        have hsame_src : ∀ d₁ d₂ : GraphDart W.G, d₁.1.1 = d₂.1.1 → d₁.1 ∈ S6 → d₂.1 ∈ S6 := by
          intro d₁ d₂ hsrc hd1
          have hsc : W.emb.σ⁻¹.SameCycle d₁ d₂ := Perm.sameCycle_inv.mpr (W.emb.σ_trans d₁ d₂ hsrc)
          obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
          clear hsrc hsc
          induction n with
          | zero => simpa using hd1
          | succ m ihm =>
            rw [pow_succ', Perm.mul_apply]
            exact hσinv_cl ((W.emb.σ⁻¹ ^ m) d₁) ihm
        intro d
        have hd_act : d.1.1 ∈ W.verts := (W.hsupp d.2).1
        have hb1_act : b1 ∈ W.verts := by
          have h0 : W.outerCycle.get ib0 ∈ W.verts := (W.hsupp (W.outerDartCCW ib0).2).1
          rwa [hb1_eq] at h0
        obtain ⟨wk⟩ := W.hconn b1 hb1_act d.1.1 hd_act
        suffices hwalk : ∀ {x y : V} (q0 : W.G.Walk x y),
            (∃ d0 : GraphDart W.G, d0.1.1 = x ∧ d0.1 ∈ S6) →
            ∀ d1 : GraphDart W.G, d1.1.1 = y → d1.1 ∈ S6 by
          exact hwalk wk ⟨W.outerDartCCW ib0, hb1_eq, by
            change (W.outerCycle.get ib0, W.outerCycle.get (cycNext W.houter_len ib0)) ∈ S6
            rw [hb1_eq, hb2_eq]; simp [S6]⟩ d rfl
        intro x y q0
        induction q0 with
        | nil => rintro ⟨d0, hd0s, hd0m⟩ d1 hd1s; exact hsame_src d0 d1 (hd0s.trans hd1s.symm) hd0m
        | @cons x1 x2 x3 h12 _ ih =>
          rintro ⟨d0, hd0s, hd0m⟩
          apply ih
          have h12m : (⟨(x1, x2), h12⟩ : GraphDart W.G).1 ∈ S6 := hsame_src d0 _ hd0s hd0m
          exact ⟨dartAlpha W.G ⟨(x1, x2), h12⟩, rfl, hα_cl _ h12m⟩
      classical
      have hsub_e : W.G.edgeFinset ⊆ ({s(b1, b2), s(b2, a1), s(a1, b1)} : Finset (Sym2 V)) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : W.G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          have hm := hclosed ⟨(x, y), hxy⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm ⊢
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [Sym2.eq_swap]
      have hcard : W.numEdges ≤ 3 := by
        unfold WTriangulation.numEdges
        convert (Finset.card_le_card hsub_e).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
      omega
    · rw [hda] at hd1_b1 hd1_b2
      by_cases hp : 2 < p
      · have h1 : W.G.Adj (a_path[0]'(by omega)) (a_path[p - 1]'(by omega)) := by
          rw [tb.hab_end]; exact (W.G.adj_comm _ _).mp hd1_b1
        exact tb.ha_chordless 0 (p - 1) (by omega) (by omega) h1
      · by_cases hq : 2 < q
        · exact hno11 1 (by omega) (by omega) ((W.G.adj_comm _ _).mp hd1_b2)
        · have hr3 : 2 < r := by omega
          have hb2_c0 : b2 = c_path[0]'(by omega) := by
            rw [← tb.hbc_end]; simp_rw [show b_path.length - 1 = 1 by omega]; rfl
          have ha1_cr : a1 = c_path[r - 1]'(by omega) := tb.hca_end.symm
          rw [hb2_c0, ha1_cr] at hd1_b2
          exact tb.hc_chordless 0 (r - 1) (by omega) (by omega) hd1_b2
  -- Define `V_a = {u | u ∉ a_path.tail ∧ u ≠ b2 ∧ ∃ i, 0 < i ∧ i < p ∧ W.G.Adj u a_path[i]}`!
  let V_a : Set V := {u | (∀ (i : ℕ) (hi : i < p), 0 < i → u ≠ a_path[i]'hi) ∧
    u ≠ b2 ∧ ∃ (i : ℕ) (hi : i < p), 0 < i ∧ W.G.Adj u (a_path[i]'hi)}
  -- Crucial: EVERY `u ∈ V_a` with `u ≠ a1` satisfies `u ∉ W.outerCycle`!
  have hVa_not_outer : ∀ u : V, u ∈ V_a → u ≠ a1 → u ∉ W.outerCycle := by
    intro u ⟨hnot_a, hne_b2, i, hi, hi0, hadj_ui⟩ hne_a1 hout
    rcases (tb.outer_mem_iff u).mp hout with ⟨m, hm, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
    · by_cases hm0 : m = 0
      · subst hm0; exact hne_a1 rfl
      · exact hnot_a m hm (by omega) rfl
    · by_cases hj0 : j = 0
      · subst hj0
        exact hnot_a (p - 1) (by omega) (by omega) tb.hab_end.symm
      · by_cases hj1 : j = 1
        · subst hj1; exact hne_b2 rfl
        · by_cases hip : i = p - 1
          · have ha_eq : a_path[i]'hi = b_path[0]'(by omega) := by
              rw [← tb.hab_end]; simp_rw [show i = a_path.length - 1 by omega]
            rw [ha_eq] at hadj_ui
            exact tb.hb_chordless 0 j hj (by omega) ((W.G.adj_comm _ _).mp hadj_ui)
          · exact hno12 i j (by omega) hj hi0 (by omega) ((W.G.adj_comm _ _).mp hadj_ui)
    · by_cases hk0 : k = 0
      · subst hk0
        have hc0 : c_path[0]'hk = b_path[q - 1]'(by omega) := tb.hbc_end.symm
        rw [hc0] at hadj_ui
        by_cases hq2 : q = 2
        · apply hne_b2; rw [hc0]; simp_rw [show q - 1 = 1 by omega]; rfl
        · by_cases hip : i = p - 1
          · have ha_eq : a_path[i]'hi = b_path[0]'(by omega) := by
              rw [← tb.hab_end]; simp_rw [show i = a_path.length - 1 by omega]
            rw [ha_eq] at hadj_ui
            exact tb.hb_chordless 0 (q - 1) (by omega) (by omega) ((W.G.adj_comm _ _).mp hadj_ui)
          · exact hno12 i (q - 1) (by omega) (by omega) hi0 (by omega) ((W.G.adj_comm _ _).mp hadj_ui)
      · by_cases hkr : k = r - 1
        · apply hne_a1
          have hck : c_path[k]'hk = c_path[c_path.length - 1]'(by omega) := by
            simp_rw [show k = c_path.length - 1 by omega]
          rw [hck, tb.hca_end]
        · exact hno13 i k hi (by omega) hi0 (by omega) ((W.G.adj_comm _ _).mp hadj_ui)
  have hd1_Va : d1 ∈ V_a := by
    refine ⟨?_, ?_, p - 1, by omega, by omega, ?_⟩
    · intro i hi hi0 heq
      by_cases hip : i = p - 1
      · have hbi : a_path[i]'hi = b1 := by
          have : a_path[i]'hi = a_path[a_path.length - 1]'(by omega) := by
            simp_rw [show i = a_path.length - 1 by omega]
          rw [this, tb.hab_end]
        rw [heq, hbi] at hd1_b1; exact W.G.loopless.irrefl b1 hd1_b1
      · rw [heq] at hd1_b2
        exact hno12 i 1 (by omega) (by omega) hi0 (by omega) ((W.G.adj_comm _ _).mp hd1_b2)
    · exact (W.G.ne_of_adj hd1_b2).symm
    · rw [tb.hab_end]; exact (W.G.adj_comm _ _).mp hd1_b1
  have ha1_Va : a1 ∈ V_a := by
    refine ⟨?_, ?_, 1, by omega, by omega, tb.a_adj 0 (by omega)⟩
    · intro i hi hi0 heq
      have := (List.nodup_iff_injective_get.mp tb.a_nodup)
        (heq : a_path.get ⟨0, by omega⟩ = a_path.get ⟨i, hi⟩)
      have := congrArg Fin.val this; dsimp at this; omega
    · intro heq
      have h1 : W.outerCycle.get (tb.idxA 0 (by omega)) = W.outerCycle.get (tb.idxB 1 (by omega)) := by
        rw [tb.get_idxA, tb.get_idxB]; exact heq
      have h2 := congrArg Fin.val ((List.nodup_iff_injective_get.mp W.houter_nodup) h1)
      simp only [IsThreeBoundary.idxA, IsThreeBoundary.idxB] at h2; omega
  have hinner_eq_d1 : ∀ j : Fin W.outerCycle.length, j = ib0 →
      (W.innerFaceLeftOf (W.houter_adj j) (W.outerDartCCW_not_outer j)).1 = d1 := by
    rintro j rfl; rfl
  -- Prove `(restrictSet W.G V_a).Reachable d1 a1` by sweeping around `a_k` for `k = 1, ..., p - 1`!
  have hstep_a : ∀ (k : ℕ) (hk : 1 ≤ k) (hkp : k < p),
      let iv := tb.idxA k hkp
      let w_k := (W.innerFaceLeftOf (W.houter_adj iv) (W.outerDartCCW_not_outer iv)).1
      let w_prev := (W.innerFaceLeftOf (W.houter_adj (tb.idxA (k - 1) (by omega)))
        (W.outerDartCCW_not_outer (tb.idxA (k - 1) (by omega)))).1
      (restrictSet W.G V_a).Reachable w_k w_prev := by
    intro k hk hkp iv w_k w_prev
    have hip_eq : cycPrev W.houter_len iv = tb.idxA (k - 1) (by omega) := by
      have h1 : cycNext W.houter_len (tb.idxA (k - 1) (by omega)) = iv := by
        rw [tb.cycNext_idxA (k - 1) (by omega)]
        exact Fin.ext (by simp only [iv, IsThreeBoundary.idxA]; omega)
      rw [← h1, cycPrev_cycNext]
    have huprev : W.outerCycle.get (cycPrev W.houter_len iv) = a_path[k - 1]'(by omega) := by
      rw [hip_eq]; exact tb.get_idxA (k - 1) (by omega)
    have hunext : W.outerCycle.get (cycNext W.houter_len iv) =
        if h : k + 1 < p then a_path[k + 1]'h else b2 := by
      split_ifs with hlt
      · rw [tb.cycNext_idxA k hlt]; exact tb.get_idxA (k + 1) hlt
      · have hiv_b0 : iv = tb.idxB 0 (by omega) := Fin.ext (by
          simp only [iv, IsThreeBoundary.idxA, IsThreeBoundary.idxB]; omega)
        rw [hiv_b0, tb.cycNext_idxB 0 (by omega)]; exact tb.get_idxB 1 (by omega)
    have hne_w : w_k ≠ W.outerCycle.get (cycPrev W.houter_len iv) := by
      rw [huprev]
      intro hwk_eq
      have hwk_adj : W.G.Adj (W.outerCycle.get (cycNext W.houter_len iv)) w_k :=
        (W.innerFaceLeftOf (W.houter_adj iv) (W.outerDartCCW_not_outer iv)).2.2.2.1
      rw [hunext, hwk_eq] at hwk_adj
      split_ifs at hwk_adj with hlt
      · exact tb.ha_chordless (k - 1) (k + 1) hlt (by omega) ((W.G.adj_comm _ _).mp hwk_adj)
      · by_cases hk1 : k = 1
        · have hiv_b0 : iv = ib0 := Fin.ext (by
            simp only [iv, ib0, IsThreeBoundary.idxA, IsThreeBoundary.idxB]; omega)
          have hwk_d1 : w_k = d1 := hinner_eq_d1 iv hiv_b0
          have ha0_eq : a_path[k - 1]'(by omega) = a1 := by
            simp_rw [show k - 1 = 0 by omega]; rfl
          exact hd1_ne_a1 (hwk_d1.symm.trans (hwk_eq.trans ha0_eq))
        · exact hno12 (k - 1) 1 (by omega) (by omega) (by omega) (by omega)
            ((W.G.adj_comm _ _).mp hwk_adj)
    have hsub_S : {u | W.G.Adj (W.outerCycle.get iv) u ∧
        u ≠ W.outerCycle.get (cycPrev W.houter_len iv) ∧
        u ≠ W.outerCycle.get (cycNext W.houter_len iv)} ⊆ V_a := by
      intro u ⟨hadj_vu, hne_p, hne_n⟩
      rw [tb.get_idxA] at hadj_vu
      rw [huprev] at hne_p
      rw [hunext] at hne_n
      refine ⟨?_, ?_, k, hkp, by omega, (W.G.adj_comm _ _).mp hadj_vu⟩
      · intro m hm hm0 rfl
        by_cases hmk : m = k
        · subst hmk; exact W.G.loopless.irrefl _ hadj_vu
        · by_cases h1 : m + 1 = k
          · apply hne_p; simp_rw [show m = k - 1 by omega]
          · by_cases h2 : k + 1 = m
            · split_ifs at hne_n with hlt
              · apply hne_n; simp_rw [show m = k + 1 by omega]
              · omega
            · by_cases hlt : m < k
              · exact tb.ha_chordless m k hkp (by omega) ((W.G.adj_comm _ _).mp hadj_vu)
              · exact tb.ha_chordless k m hm (by omega) hadj_vu
      · intro rfl
        split_ifs at hne_n with hlt
        · exact hno12 k 1 hlt (by omega) (by omega) (by omega) hadj_vu
        · exact hne_n rfl
    have hr := W.innerSweep_reachable iv hne_w
    have hle : restrictSet W.G {u | W.G.Adj (W.outerCycle.get iv) u ∧
        u ≠ W.outerCycle.get (cycPrev W.houter_len iv) ∧
        u ≠ W.outerCycle.get (cycNext W.houter_len iv)} ≤ restrictSet W.G V_a :=
      fun _ _ h => ⟨h.1, hsub_S h.2.1, hsub_S h.2.2⟩
    have hr' : (restrictSet W.G V_a).Reachable w_k
        (W.innerFaceLeftOf (W.houter_adj (cycPrev W.houter_len iv))
          (W.outerDartCCW_not_outer (cycPrev W.houter_len iv))).1 := by
      obtain ⟨q0⟩ := hr; exact ⟨q0.map (SimpleGraph.Hom.ofLE hle)⟩
    have hw_eq : (W.innerFaceLeftOf (W.houter_adj (cycPrev W.houter_len iv))
        (W.outerDartCCW_not_outer (cycPrev W.houter_len iv))).1 = w_prev := by
      dsimp only [w_prev]; rw [hip_eq]
    rwa [hw_eq] at hr'
  -- Chain `hstep_a` from `k = p - 1` down to `k = 1`, then one step from `w_0` to `a1`!
  have hreach_d1_a1 : (restrictSet W.G V_a).Reachable d1 a1 := by
    have hchain : ∀ (m : ℕ) (hm : m < p),
        (restrictSet W.G V_a).Reachable
          (W.innerFaceLeftOf (W.houter_adj (tb.idxA m hm))
            (W.outerDartCCW_not_outer (tb.idxA m hm))).1
          (W.innerFaceLeftOf (W.houter_adj (tb.idxA 0 (by omega)))
            (W.outerDartCCW_not_outer (tb.idxA 0 (by omega)))).1 := by
      intro m; induction m with
      | zero => intro _; exact Reachable.rfl
      | succ j ihj =>
        intro hj
        exact (hstep_a (j + 1) (by omega) hj).trans (ihj (by omega))
    have hd1_eq : (W.innerFaceLeftOf (W.houter_adj (tb.idxA (p - 1) (by omega)))
        (W.outerDartCCW_not_outer (tb.idxA (p - 1) (by omega)))).1 = d1 :=
      hinner_eq_d1 (tb.idxA (p - 1) (by omega)) (Fin.ext (by
        simp [IsThreeBoundary.idxA, ib0, IsThreeBoundary.idxB, p]))
    let w0_sub := W.innerFaceLeftOf (W.houter_adj (tb.idxA 0 (by omega)))
      (W.outerDartCCW_not_outer (tb.idxA 0 (by omega)))
    let w0 := w0_sub.1
    have hw0_adj : W.G.Adj w0 a1 := by
      have h0 : W.G.Adj w0 (W.outerCycle.get (tb.idxA 0 (by omega))) := w0_sub.2.2.2.2.1
      rwa [tb.get_idxA 0 (by omega)] at h0
    have hw0_a2 : W.G.Adj (a_path[1]'(by omega)) w0 := by
      have h0 : W.G.Adj (W.outerCycle.get (cycNext W.houter_len (tb.idxA 0 (by omega)))) w0 :=
        w0_sub.2.2.2.1
      rwa [tb.cycNext_idxA 0 (by omega), tb.get_idxA 1 (by omega)] at h0
    have hw0_Va : w0 ∈ V_a := by
      refine ⟨?_, ?_, 1, by omega, by omega, (W.G.adj_comm _ _).mp hw0_a2⟩
      · intro i hi hi0 heq
        by_cases hi1 : i = 1
        · subst hi1; rw [heq] at hw0_a2; exact W.G.loopless.irrefl _ hw0_a2
        · rw [heq] at hw0_adj
          exact tb.ha_chordless 0 i hi (by omega) ((W.G.adj_comm _ _).mp hw0_adj)
      · intro heq
        by_cases hp2 : p = 2
        · have hφ0 : (W.emb.φ (W.outerDartCCW (tb.idxA 0 (by omega)))).1 =
              (W.outerCycle.get (cycNext W.houter_len (tb.idxA 0 (by omega))), w0) :=
            w0_sub.2.2.2.2.2.1
          have hφ02 : (W.emb.φ (W.emb.φ (W.outerDartCCW (tb.idxA 0 (by omega))))).1 =
              (w0, W.outerCycle.get (tb.idxA 0 (by omega))) :=
            w0_sub.2.2.2.2.2.2.1
          have ha1_b1 : W.outerCycle.get (cycNext W.houter_len (tb.idxA 0 (by omega))) = b1 := by
            rw [tb.cycNext_idxA 0 (by omega), tb.get_idxA 1 (by omega)]
            have h1p : a_path[1]'(by omega) = a_path[a_path.length - 1]'(by omega) := by
              congr 1; omega
            rw [h1p, tb.hab_end]
          rw [ha1_b1, heq] at hφ0
          rw [tb.get_idxA 0 (by omega), heq] at hφ02
          have hda_eq : W.emb.φ (W.outerDartCCW (tb.idxA 0 (by omega))) = W.outerDartCCW ib0 :=
            Subtype.ext (hφ0.trans (Prod.ext hb1_eq.symm hb2_eq.symm))
          rw [hda_eq] at hφ02
          have hd1_φ : (W.emb.φ (W.outerDartCCW ib0)).1 = (W.outerCycle.get (cycNext W.houter_len ib0), d1) :=
            d1_sub.2.2.2.2.2.1
          have hd1_eq' : d1 = a1 := (Prod.mk.inj (hd1_φ.symm.trans hφ02)).2
          exact hd1_ne_a1 hd1_eq'
        · rw [heq] at hw0_a2
          exact hno12 1 1 (by omega) (by omega) (by omega) (by omega) hw0_a2
    have hlast : (restrictSet W.G V_a).Reachable w0 a1 :=
      (show (restrictSet W.G V_a).Adj w0 a1 from ⟨hw0_adj, hw0_Va, ha1_Va⟩).reachable
    have h1 := hchain (p - 1) (by omega)
    rw [hd1_eq] at h1
    exact h1.trans hlast
  -- Pick a shortest walk from `d1` to `a1` in `restrictSet W.G V_a`!
  classical
  have hex_w : ∃ n : ℕ, ∃ w : (restrictSet W.G V_a).Walk d1 a1, w.length = n := by
    obtain ⟨w⟩ := hreach_d1_a1; exact ⟨w.length, w, rfl⟩
  let nmin := Nat.find hex_w
  let w_min : (restrictSet W.G V_a).Walk d1 a1 := Classical.choose (Nat.find_spec hex_w)
  have hw_len : w_min.length = nmin := Classical.choose_spec (Nat.find_spec hex_w)
  have hw_min : ∀ w : (restrictSet W.G V_a).Walk d1 a1, nmin ≤ w.length := fun w =>
    Nat.find_min' hex_w ⟨w, rfl⟩
  have hsup_len : w_min.support.length = nmin + 1 := by rw [Walk.length_support, hw_len]
  have hnmin_pos : 1 ≤ nmin := by
    by_contra h0; push Not at h0
    have h0' : w_min.length = 0 := by omega
    exact hd1_ne_a1 (Walk.eq_of_length_eq_zero h0')
  -- `w_min` is shortest ⇒ its support is `Nodup` and completely chordless in `W.G`!
  have hsup_mem_Va : ∀ u ∈ w_min.support, u ∈ V_a := by
    intro u hu
    have hstep : ∀ {x y : V} (q0 : (restrictSet W.G V_a).Walk x y),
        x ∈ V_a → ∀ z ∈ q0.support, z ∈ V_a := by
      intro x y q0 hx z hz
      induction q0 with
      | nil => simp at hz; rwa [hz]
      | cons h12 _ ih =>
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hx
        · exact ih h12.2.2 hz'
    exact hstep w_min hd1_Va u hu
  have hsplit : ∀ {x y : V} (q0 : (restrictSet W.G V_a).Walk x y) (k : ℕ) (hk : k < q0.support.length),
      (∃ q1 : (restrictSet W.G V_a).Walk x (q0.support[k]'hk), q1.length = k) ∧
      (∃ q2 : (restrictSet W.G V_a).Walk (q0.support[k]'hk) y, q2.length = q0.length - k) := by
    intro x y q0
    induction q0 with
    | nil =>
      intro k hk; simp only [Walk.support_nil, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨⟨Walk.nil, rfl⟩, ⟨Walk.nil, rfl⟩⟩
    | cons h12 q' ih =>
      intro k hk
      cases k with
      | zero => exact ⟨⟨Walk.nil, rfl⟩, ⟨Walk.cons h12 q', by simp⟩⟩
      | succ m =>
        have hm : m < q'.support.length := by simp only [Walk.support_cons, List.length_cons] at hk; omega
        obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := ih m hm
        exact ⟨⟨Walk.cons h12 q1, by simp [hq1]⟩, ⟨q2, by simp [hq2]⟩⟩
  have hsup_nodup : w_min.support.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by have : i.val ≠ j.val := fun h => hne (Fin.ext h); omega)
    obtain ⟨⟨q1, hq1⟩, _⟩ := hsplit w_min i.val i.isLt
    obtain ⟨_, ⟨q2, hq2⟩⟩ := hsplit w_min j.val j.isLt
    have heq : w_min.support[i.val]'i.isLt = w_min.support[j.val]'j.isLt := hij
    have hcast_len : ∀ {u v : V} (h : u = v) (q : (restrictSet W.G V_a).Walk v a1),
        (h ▸ q).length = q.length := by rintro u _ rfl q; rfl
    let w_short : (restrictSet W.G V_a).Walk d1 a1 := q1.append (heq ▸ q2)
    have hshort_len : w_short.length = i.val + (w_min.length - j.val) := by
      change (q1.append (heq ▸ q2)).length = _
      rw [Walk.length_append, hq1, hcast_len heq q2, hq2]
    have := hw_min w_short
    omega
  have hsup_no_chord : ∀ (i j : ℕ) (hj : j < w_min.support.length) (_hab : i + 2 ≤ j),
      ¬ W.G.Adj (w_min.support[i]'(by omega)) (w_min.support[j]'hj) := by
    intro i j hj hab hadj
    obtain ⟨⟨q1, hq1⟩, _⟩ := hsplit w_min i (by omega)
    obtain ⟨_, ⟨q2, hq2⟩⟩ := hsplit w_min j hj
    have hadj_Va : (restrictSet W.G V_a).Adj (w_min.support[i]'(by omega)) (w_min.support[j]'hj) :=
      ⟨hadj, hsup_mem_Va _ (List.getElem_mem _), hsup_mem_Va _ (List.getElem_mem _)⟩
    let w_short : (restrictSet W.G V_a).Walk d1 a1 := q1.append (Walk.cons hadj_Va q2)
    have hshort_len : w_short.length = i + 1 + (w_min.length - j) := by
      simp [w_short, hq1, hq2]; omega
    have := hw_min w_short
    omega
  let d_path := w_min.support.dropLast
  have hd_len : d_path.length = nmin := by simp [d_path, hsup_len]
  have hd_get : ∀ (k : ℕ) (hk : k < d_path.length), d_path[k]'hk = w_min.support[k]'(by omega) := fun k hk => by
    simp [d_path]
  have hw_sup_head : w_min.support[0]'(by omega) = d1 := by
    have haux : ∀ {x y : V} (q0 : (restrictSet W.G V_a).Walk x y),
        q0.support[0]'(by simp) = x := fun q0 => by cases q0 <;> rfl
    exact haux w_min
  have hw_sup_last : w_min.support[nmin]'(by omega) = a1 := by
    have := Walk.getLast_support w_min
    rw [List.getLast_eq_getElem] at this
    simpa [hsup_len] using this
  have hw_sup_adj : ∀ (k : ℕ) (hk : k + 1 < w_min.support.length),
      W.G.Adj (w_min.support[k]'(by omega)) (w_min.support[k + 1]'hk) := by
    have haux : ∀ {x y : V} (q0 : (restrictSet W.G V_a).Walk x y) (k : ℕ) (hk : k + 1 < q0.support.length),
        W.G.Adj (q0.support[k]'(by omega)) (q0.support[k + 1]'hk) := by
      intro x y q0
      induction q0 with
      | nil => intro k hk; simp at hk
      | cons h12 q' ih =>
        intro k hk
        cases k with
        | zero =>
          cases q' with
          | nil => exact h12.1
          | cons _ _ => exact h12.1
        | succ m => exact ih m (by simp only [Walk.support_cons, List.length_cons] at hk; omega)
    exact haux w_min
  exact
    { d_path := d_path
      hd_pos := by omega
      hd_nodup := hsup_nodup.sublist (List.dropLast_sublist _)
      hd_start_b1 := by rw [hd_get, hw_sup_head]; exact hd1_b1
      hd_start_b2 := by rw [hd_get, hw_sup_head]; exact hd1_b2
      hd_start_face := by
        obtain ⟨tr, htr_mem, htr_eq⟩ := hd1_face
        exact ⟨tr, htr_mem, by rw [hd_get, hw_sup_head]; exact htr_eq⟩
      hd_end_a1 := by
        rw [hd_get]
        have h1 := hw_sup_adj (nmin - 1) (by omega)
        simp_rw [show nmin - 1 + 1 = nmin by omega] at h1
        rw [hw_sup_last] at h1
        simpa [hd_len] using h1
      hd_adj := fun k hk => by
        rw [hd_get, hd_get]; exact hw_sup_adj k (by omega)
      hd_not_outer := fun u hu => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
        rw [hd_get k hk]
        apply hVa_not_outer _ (hsup_mem_Va _ (List.getElem_mem _))
        intro heq
        have heq2 : w_min.support.get ⟨k, by omega⟩ = w_min.support.get ⟨nmin, by omega⟩ :=
          heq.trans hw_sup_last.symm
        have := congrArg Fin.val ((List.nodup_iff_injective_get.mp hsup_nodup) heq2)
        dsimp at this; omega
      hd_chordless := fun i j hj hab => by
        rw [hd_get, hd_get]; exact hsup_no_chord i j (by omega) hab
      hd_no_a1_chord := fun k hk => by
        rw [hd_get]
        have hnc := hsup_no_chord k nmin (by omega) (by omega)
        intro hadj
        exact hnc (by rwa [hw_sup_last])
      hd_has_a_nbr := fun k hk => by
        rw [hd_get k hk]
        have ⟨_, _, i, hi, hi0, hadj⟩ := hsup_mem_Va (w_min.support[k]'(by omega)) (List.getElem_mem _)
        exact ⟨i, hi, hi0, hadj⟩ }

end AdjacentPath

/-! ### Case 2.2 Discrete Separation Lemma (`z ∈ {x, x - 1}`) -/

section Case22Separation

/-- Packaged best `(z, w)` chord found in Case 2.2 of Property 14. -/
structure BestZWResult (T_cur : WTriangulation V) (a_path d_path : List V)
    (x y : ℕ) where
  z : ℕ
  w : ℕ
  hz_le : z ≤ x
  hy_le : y ≤ w
  hw_lt : w < a_path.length
  hne : (z, w) ≠ (x, y)
  hz_alt : z = x ∨ (0 < x ∧ z = x - 1)
  hadj : ∀ (hz : z < d_path.length), T_cur.G.Adj (d_path[z]'hz) (a_path[w]'hw_lt)
  hz_max : ∀ (z' w' : ℕ) (hz' : z' < d_path.length) (hw' : w' < a_path.length),
    z < z' → z' ≤ x → y ≤ w' → (z', w') ≠ (x, y) → ¬ T_cur.G.Adj (d_path[z']'hz') (a_path[w']'hw')
  hw_min : ∀ (w' : ℕ) (hz : z < d_path.length) (hw' : w' < a_path.length),
    y ≤ w' → w' < w → (z, w') ≠ (x, y) → ¬ T_cur.G.Adj (d_path[z]'hz) (a_path[w']'hw')

/-- Discrete Case 2.2 separation lemma: given `T_cur = T_{d_x a_y}` with `(x, y) ≠ (0, p - 1)`,
edge `d_0 a_{p-1}`, and the inductive invariant that every `k < x` has a neighbor `a_w` with `y ≤ w`,
finds `(z, w)` maximizing `z ≤ x` then minimizing `w ≥ y` with `(z, w) ≠ (x, y)` and proves
`z ∈ {x, x - 1}` without any continuous Jordan curve argument! -/
def case22_find_best_zw (T_cur : WTriangulation V)
    (a_path d_path : List V)
    (x y : ℕ) (hx : x < d_path.length) (hy : y < a_path.length)
    (hne_base : (x, y) ≠ (0, a_path.length - 1))
    (hd0_ap : T_cur.G.Adj (d_path[0]'(by omega)) (a_path[a_path.length - 1]'(by omega)))
    (hprev : ∀ (k : ℕ) (hk : k < x), ∃ (w : ℕ) (hw : w < a_path.length),
      y ≤ w ∧ T_cur.G.Adj (d_path[k]'(by omega)) (a_path[w]'hw)) :
    BestZWResult T_cur a_path d_path x y := by
  classical
  let hasEdge : ℕ → ℕ → Prop := fun z w =>
    ∃ (hz : z < d_path.length) (hw : w < a_path.length),
      y ≤ w ∧ (z, w) ≠ (x, y) ∧ T_cur.G.Adj (d_path[z]'hz) (a_path[w]'hw)
  let Zs : Finset ℕ := (Finset.range (x + 1)).filter (fun z => ∃ w ∈ Finset.Ico y a_path.length, hasEdge z w)
  have hZs_ne : Zs.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      a_path.length - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by omega, by omega, by omega, hne_base.symm, hd0_ap⟩⟩
  let z := Zs.max' hZs_ne
  have hz_mem : z ∈ Zs := Finset.max'_mem Zs hZs_ne
  have hz_le : z ≤ x := by
    have := (Finset.mem_filter.mp hz_mem).1
    rw [Finset.mem_range] at this; omega
  let Ws : Finset ℕ := (Finset.Ico y a_path.length).filter (fun w => hasEdge z w)
  have hWs_ne : Ws.Nonempty := by
    obtain ⟨w0, hw0_ico, hw0_e⟩ := (Finset.mem_filter.mp hz_mem).2
    exact ⟨w0, Finset.mem_filter.mpr ⟨hw0_ico, hw0_e⟩⟩
  let w := Ws.min' hWs_ne
  have hw_mem : w ∈ Ws := Finset.min'_mem Ws hWs_ne
  have hw_ico : w ∈ Finset.Ico y a_path.length := (Finset.mem_filter.mp hw_mem).1
  have hy_le : y ≤ w := (Finset.mem_Ico.mp hw_ico).1
  have hw_lt : w < a_path.length := (Finset.mem_Ico.mp hw_ico).2
  have hzw_e : hasEdge z w := (Finset.mem_filter.mp hw_mem).2
  have hne : (z, w) ≠ (x, y) := hzw_e.2.2.2.1
  have hz_alt : z = x ∨ (0 < x ∧ z = x - 1) := by
    by_cases hx0 : x = 0
    · left; omega
    · obtain ⟨w1, hw1_lt, hw1_ge, hw1_adj⟩ := hprev (x - 1) (by omega)
      have hxm1_in : x - 1 ∈ Zs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          w1, Finset.mem_Ico.mpr ⟨hw1_ge, hw1_lt⟩,
          by omega, hw1_lt, hw1_ge, fun h => by have := (Prod.mk.inj h).1; omega, hw1_adj⟩
      have hle := Finset.le_max' Zs (x - 1) hxm1_in
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨by omega, by omega⟩
  exact
    { z := z
      w := w
      hz_le := hz_le
      hy_le := hy_le
      hw_lt := hw_lt
      hne := hne
      hz_alt := hz_alt
      hadj := fun _ => hzw_e.2.2.2.2
      hz_max := fun z' w' hz' hw' hzz' hz'x hyw' hne' hadj' => by
        have hz'_in : z' ∈ Zs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          w', Finset.mem_Ico.mpr ⟨hyw', hw'⟩, hz', hw', hyw', hne', hadj'⟩
        have := Finset.le_max' Zs z' hz'_in
        omega
      hw_min := fun w' hz hw' hyw' hww' hne' hadj' => by
        have hw'_in : w' ∈ Ws := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hyw', hw'⟩,
          hz, hw', hyw', hne', hadj'⟩
        have := Finset.min'_le Ws w' hw'_in
        omega }

end Case22Separation

end

end OuterplanarPartition
