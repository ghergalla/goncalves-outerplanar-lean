import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Outerplanar Graphs and Chordal Outerplanar Graph (COG) Gluing Toolkit

This module formalizes:
- `IsOuterplanar`: finite simple graphs admitting a cyclic vertex ordering with no crossing chords.
- `IsChordal`: simple graphs in which every cycle of length ≥ 4 has a chord.
- `IsCOG`: Chordal Outerplanar Graphs (`IsOuterplanar G ∧ IsChordal G`).
- `IsCOGBridge` and `IsSide`: bridges (0 common neighbors) and sides (≤ 1 common neighbor) in COGs.
- The reusable COG gluing toolkit:
  - induced subgraphs / vertex deletion (`IsCOG.deleteVert_isCOG`, `IsCOG.induce`),
  - deleting bridges (`IsCOG.deleteEdges_of_bridges`),
  - disjoint union (`IsCOG.sup_disjoint`),
  - 1-sum at a single vertex (`IsCOG.oneSum`),
  - side-to-side edge gluing (`IsCOG.twoSum_side`),
  - gluing along a bridge path or general bridge-separated decomposition (`IsCOG.glueAlongBridges`),
  - attaching a triangle along a side (`IsCOG.attachTriangle_side`).
-/

namespace OuterplanarPartition

open SimpleGraph

section NonCrossing

/-- Two chords `{a, b}` and `{c, d}` on `ℕ` cross iff their endpoints strictly interleave. -/
def Crosses (a b c d : ℕ) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

lemma crosses_symm_left (a b c d : ℕ) : Crosses a b c d ↔ Crosses b a c d := by
  simp [Crosses, min_comm, max_comm]

lemma crosses_symm_right (a b c d : ℕ) : Crosses a b c d ↔ Crosses a b d c := by
  simp [Crosses, min_comm, max_comm]

lemma crosses_comm (a b c d : ℕ) : Crosses a b c d ↔ Crosses c d a b := by
  simp [Crosses, or_comm]

lemma not_crosses_of_eq_left (a c d : ℕ) : ¬ Crosses a a c d := by
  unfold Crosses; omega

lemma not_crosses_of_eq_right (a b c : ℕ) : ¬ Crosses a b c c := by
  unfold Crosses; omega

lemma crosses_of_lt {a b c d : ℕ} (hab : a < b) (hcd : c < d) :
    Crosses a b c d ↔ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  unfold Crosses; omega

/-- If two maps `f, g : α → ℕ` induce the exact same strict order on `S`, they preserve `Crosses`. -/
lemma crosses_iff_order_equiv {α : Type*} {f g : α → ℕ} {S : Set α}
    (hord : ∀ x ∈ S, ∀ y ∈ S, f x < f y ↔ g x < g y)
    {a b c d : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    Crosses (f a) (f b) (f c) (f d) ↔ Crosses (g a) (g b) (g c) (g d) := by
  have heq : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y := fun x hx y hy => by
    constructor
    · intro hxy
      rcases lt_trichotomy (g x) (g y) with h | h | h
      · exact absurd ((hord x hx y hy).mpr h) (by omega)
      · exact h
      · exact absurd ((hord y hy x hx).mpr h) (by omega)
    · intro hxy
      rcases lt_trichotomy (f x) (f y) with h | h | h
      · exact absurd ((hord x hx y hy).mp h) (by omega)
      · exact h
      · exact absurd ((hord y hy x hx).mp h) (by omega)
  by_cases hab : f a = f b
  · have hab' : g a = g b := (heq a ha b hb).mp hab
    simp [hab, hab', not_crosses_of_eq_left]
  by_cases hcd : f c = f d
  · have hcd' : g c = g d := (heq c hc d hd).mp hcd
    simp [hcd, hcd', not_crosses_of_eq_right]
  wlog hlt1 : f a < f b generalizing a b
  · rw [crosses_symm_left (f a), crosses_symm_left (g a)]
    exact this hb ha (Ne.symm hab) (by omega)
  wlog hlt2 : f c < f d generalizing c d
  · rw [crosses_symm_right (f a), crosses_symm_right (g a)]
    exact this hd hc (Ne.symm hcd) (by omega)
  have hlt1' : g a < g b := (hord a ha b hb).mp hlt1
  have hlt2' : g c < g d := (hord c hc d hd).mp hlt2
  rw [crosses_of_lt hlt1 hlt2, crosses_of_lt hlt1' hlt2',
      hord a ha c hc, hord c hc b hb, hord b hb d hd,
      hord c hc a ha, hord a ha d hd, hord d hd b hb]

/-- Reversal `x ↦ B - x` on `[0, B]` preserves crossing. -/
lemma crosses_rev {B a b c d : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) (hd : d ≤ B) :
    Crosses (B - a) (B - b) (B - c) (B - d) ↔ Crosses a b c d := by
  by_cases hab : a = b
  · simp [hab, not_crosses_of_eq_left]
  by_cases hcd : c = d
  · simp [hcd, not_crosses_of_eq_right]
  wlog hlt1 : a < b generalizing a b
  · rw [crosses_symm_left, crosses_symm_left a]
    exact this hb ha (Ne.symm hab) (by omega)
  wlog hlt2 : c < d generalizing c d
  · rw [crosses_symm_right, crosses_symm_right a]
    exact this hd hc (Ne.symm hcd) (by omega)
  rw [crosses_symm_left (B - a), crosses_symm_right (B - b),
      crosses_of_lt (by omega : B - b < B - a) (by omega : B - d < B - c),
      crosses_of_lt hlt1 hlt2]
  omega

/-- Cyclic shift `x ↦ if k ≤ x then x - k else x + B - k` on `[0, B)` preserves crossing. -/
lemma crosses_shift {B k a b c d : ℕ}
    (hk : k ≤ B) (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) :
    Crosses (if k ≤ a then a - k else a + B - k)
            (if k ≤ b then b - k else b + B - k)
            (if k ≤ c then c - k else c + B - k)
            (if k ≤ d then d - k else d + B - k) ↔
    Crosses a b c d := by
  let sh := fun x => if k ≤ x then x - k else x + B - k
  change Crosses (sh a) (sh b) (sh c) (sh d) ↔ Crosses a b c d
  by_cases hab : a = b
  · simp [hab, not_crosses_of_eq_left]
  by_cases hcd : c = d
  · simp [hcd, not_crosses_of_eq_right]
  wlog hlt1 : a < b generalizing a b
  · rw [crosses_symm_left (sh a), crosses_symm_left a]
    exact this hb ha (Ne.symm hab) (by omega)
  wlog hlt2 : c < d generalizing c d
  · rw [crosses_symm_right (sh a), crosses_symm_right a]
    exact this hd hc (Ne.symm hcd) (by omega)
  rw [crosses_of_lt hlt1 hlt2]
  dsimp only [sh, Crosses]
  by_cases hka : k ≤ a <;> by_cases hkb : k ≤ b <;> by_cases hkc : k ≤ c <;> by_cases hkd : k ≤ d <;>
    simp only [hka, hkb, hkc, hkd, ↓reduceIte] <;> omega

/-- Reflection fixing `0` and reversing `1..B-1` preserves crossing. -/
lemma crosses_refl_fix_zero {B a b c d : ℕ}
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) :
    Crosses (if a = 0 then 0 else B - a)
            (if b = 0 then 0 else B - b)
            (if c = 0 then 0 else B - c)
            (if d = 0 then 0 else B - d) ↔
    Crosses a b c d := by
  let rf := fun x => if x = 0 then 0 else B - x
  change Crosses (rf a) (rf b) (rf c) (rf d) ↔ Crosses a b c d
  by_cases hab : a = b
  · simp [hab, not_crosses_of_eq_left]
  by_cases hcd : c = d
  · simp [hcd, not_crosses_of_eq_right]
  wlog hlt1 : a < b generalizing a b
  · rw [crosses_symm_left (rf a), crosses_symm_left a]
    exact this hb ha (Ne.symm hab) (by omega)
  wlog hlt2 : c < d generalizing c d
  · rw [crosses_symm_right (rf a), crosses_symm_right a]
    exact this hd hc (Ne.symm hcd) (by omega)
  rw [crosses_of_lt hlt1 hlt2]
  dsimp only [rf, Crosses]
  have hb0 : b ≠ 0 := by omega
  have hd0 : d ≠ 0 := by omega
  by_cases ha0 : a = 0 <;> by_cases hc0 : c = 0 <;>
    simp only [ha0, hb0, hc0, hd0, ↓reduceIte] <;> omega

/-- Separation helper: if `{a, b}` lies in `{0} ∪ [L, ∞)` and `{c, d}` lies in `[0, L]`,
they cannot cross! -/
lemma not_crosses_zero_split {L a b c d : ℕ}
    (ha : a = 0 ∨ L ≤ a) (hb : b = 0 ∨ L ≤ b) (hc : c ≤ L) (hd : d ≤ L) :
    ¬ Crosses a b c d := by
  unfold Crosses; omega

/-- An injective vertex ordering `π : V ↪ ℕ` is non-crossing for `G` if no two edges cross. -/
def IsNonCrossing {V : Type*} (G : SimpleGraph V) (π : V ↪ ℕ) : Prop :=
  ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y → ¬ Crosses (π u) (π v) (π x) (π y)

/-- A finite simple graph `G` is outerplanar iff there exists a bijection `V ≃ Fin |V|`
such that no two edges cross as chords of the cycle. -/
def IsOuterplanar {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ π : V ≃ Fin (Fintype.card V),
    ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y → ¬ Crosses (π u) (π v) (π x) (π y)

/-- Equivalence between `IsOuterplanar` (bijection to `Fin |V|`) and existence of a
non-crossing embedding `V ↪ ℕ`. -/
lemma isOuterplanar_iff_emb_nat {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsOuterplanar G ↔ ∃ π : V ↪ ℕ, IsNonCrossing G π := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨π.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩, ?_⟩
    intro u v x y huv hxy
    exact hπ huv hxy
  · rintro ⟨π, hπ⟩
    classical
    let S : Finset ℕ := Finset.univ.image π
    have hcard : S.card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ]
    let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let eFin : Fin (Fintype.card V) ≃o Fin S.card := Fin.castOrderIso hcard.symm
    let f : Fin (Fintype.card V) ↪o ℕ :=
      (eFin.toOrderEmbedding.trans eS.toOrderEmbedding).trans (OrderEmbedding.subtype _)
    have hmem : ∀ v : V, π v ∈ S := fun v => Finset.mem_image_of_mem π (Finset.mem_univ v)
    let σ : V ≃ Fin (Fintype.card V) :=
      { toFun := fun v => eFin.symm (eS.symm ⟨π v, hmem v⟩)
        invFun := fun i =>
          have hi : f i ∈ S := (eS (eFin i)).2
          Classical.choose (Finset.mem_image.mp hi)
        left_inv := fun v => by
          have hi : f (eFin.symm (eS.symm ⟨π v, hmem v⟩)) ∈ S :=
            (eS (eFin (eFin.symm (eS.symm ⟨π v, hmem v⟩)))).2
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hi)).2
          apply π.injective
          simp [f]
        right_inv := fun i => by
          have hi : f i ∈ S := (eS (eFin i)).2
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hi)).2
          apply eFin.injective
          apply eS.injective
          ext
          simpa [f] using hspec }
    have hfσ : ∀ v : V, f (σ v) = π v := fun v => by simp [f, σ]
    refine ⟨σ, ?_⟩
    intro u v x y huv hxy hcr
    apply hπ huv hxy
    have hord : ∀ a ∈ (Set.univ : Set V), ∀ b ∈ (Set.univ : Set V),
        (σ a).val < (σ b).val ↔ π a < π b := fun a _ b _ => by
      rw [← hfσ a, ← hfσ b]
      exact f.lt_iff_lt.symm
    exact (crosses_iff_order_equiv hord trivial trivial trivial trivial).mp hcr

/-- Outerplanarity is closed under taking subgraphs (`H ≤ G`). -/
lemma IsOuterplanar.mono {V : Type*} [Fintype V] {H G : SimpleGraph V}
    (hle : H ≤ G) (hG : IsOuterplanar G) : IsOuterplanar H := by
  rcases hG with ⟨π, hπ⟩
  exact ⟨π, fun u v x y huv hxy => hπ (hle huv) (hle hxy)⟩

/-- Outerplanarity is inherited by induced subgraphs on any subtype. -/
lemma IsOuterplanar.induce {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsOuterplanar G) (S : Set V) [Fintype S] : IsOuterplanar (G.induce S) := by
  rw [isOuterplanar_iff_emb_nat] at hG ⊢
  rcases hG with ⟨π, hπ⟩
  let sub : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨sub.trans π, ?_⟩
  intro u v x y huv hxy
  exact hπ huv hxy

/-- The empty graph `⊥` is outerplanar. -/
lemma isOuterplanar_bot {V : Type*} [Fintype V] : IsOuterplanar (⊥ : SimpleGraph V) := by
  refine ⟨Fintype.equivFin V, ?_⟩
  intro u v _ _ huv
  exact huv.elim

/-- Any graph on at most 3 vertices is outerplanar. -/
lemma isOuterplanar_of_card_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 3) : IsOuterplanar G := by
  refine ⟨Fintype.equivFin V, ?_⟩
  intro u v x y _ _ hcr
  have hu := (Fintype.equivFin V u).isLt
  have hv := (Fintype.equivFin V v).isLt
  have hx := (Fintype.equivFin V x).isLt
  have hy := (Fintype.equivFin V y).isLt
  unfold Crosses at hcr
  omega

/-- Helper: two distinct common neighbors on the same open arc between `a < b` produce a crossing! -/
lemma common_neighbors_same_arc_false {a b x y : ℕ}
    (hab : a < b) (hxy : x ≠ y)
    (h1 : ¬ Crosses a x b y) (h2 : ¬ Crosses a y b x)
    (hsame : (a < x ∧ x < b ∧ a < y ∧ y < b) ∨
             ((x < a ∨ b < x) ∧ (y < a ∨ b < y))) : False := by
  rcases hsame with ⟨hax, hxb, hay, hyb⟩ | ⟨hx, hy⟩
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact h2 (by unfold Crosses; omega)
    · exact h1 (by unfold Crosses; omega)
  · rcases hx with hxa | hbx <;> rcases hy with hya | hby
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact h1 (by unfold Crosses; omega)
      · exact h2 (by unfold Crosses; omega)
    · exact h2 (by unfold Crosses; omega)
    · exact h1 (by unfold Crosses; omega)
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact h1 (by unfold Crosses; omega)
      · exact h2 (by unfold Crosses; omega)

/-- Every outerplanar graph has at most 2 common neighbors for any two distinct vertices. -/
lemma IsOuterplanar.common_neighbors_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsOuterplanar G) {u v w₁ w₂ w₃ : V} (huv : u ≠ v)
    (hu1 : G.Adj u w₁) (hv1 : G.Adj v w₁)
    (hu2 : G.Adj u w₂) (hv2 : G.Adj v w₂)
    (hu3 : G.Adj u w₃) (hv3 : G.Adj v w₃) :
    w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  by_contra h
  push Not at h
  rcases h with ⟨h12, h13, h23⟩
  rw [isOuterplanar_iff_emb_nat] at hG
  rcases hG with ⟨π, hπ⟩
  wlog hlt : π u < π v generalizing u v
  · have hne : π u ≠ π v := fun heq => huv (π.injective heq)
    exact this huv.symm hv1 hu1 hv2 hu2 hv3 hu3 (by omega)
  have hne12 : π w₁ ≠ π w₂ := fun heq => h12 (π.injective heq)
  have hne13 : π w₁ ≠ π w₃ := fun heq => h13 (π.injective heq)
  have hne23 : π w₂ ≠ π w₃ := fun heq => h23 (π.injective heq)
  have hpos : ∀ w : V, G.Adj u w → G.Adj v w →
      (π u < π w ∧ π w < π v) ∨ (π w < π u ∨ π v < π w) := fun w huw hvw => by
    have h1 : π u ≠ π w := fun heq => G.ne_of_adj huw (π.injective heq)
    have h2 : π v ≠ π w := fun heq => G.ne_of_adj hvw (π.injective heq)
    omega
  rcases hpos w₁ hu1 hv1 with h1 | h1 <;>
  rcases hpos w₂ hu2 hv2 with h2 | h2 <;>
  rcases hpos w₃ hu3 hv3 with h3 | h3
  · exact common_neighbors_same_arc_false hlt hne12 (hπ hu1 hv2) (hπ hu2 hv1) (Or.inl ⟨h1.1, h1.2, h2.1, h2.2⟩)
  · exact common_neighbors_same_arc_false hlt hne12 (hπ hu1 hv2) (hπ hu2 hv1) (Or.inl ⟨h1.1, h1.2, h2.1, h2.2⟩)
  · exact common_neighbors_same_arc_false hlt hne13 (hπ hu1 hv3) (hπ hu3 hv1) (Or.inl ⟨h1.1, h1.2, h3.1, h3.2⟩)
  · exact common_neighbors_same_arc_false hlt hne23 (hπ hu2 hv3) (hπ hu3 hv2) (Or.inr ⟨h2, h3⟩)
  · exact common_neighbors_same_arc_false hlt hne23 (hπ hu2 hv3) (hπ hu3 hv2) (Or.inl ⟨h2.1, h2.2, h3.1, h3.2⟩)
  · exact common_neighbors_same_arc_false hlt hne13 (hπ hu1 hv3) (hπ hu3 hv1) (Or.inr ⟨h1, h3⟩)
  · exact common_neighbors_same_arc_false hlt hne12 (hπ hu1 hv2) (hπ hu2 hv1) (Or.inr ⟨h1, h2⟩)
  · exact common_neighbors_same_arc_false hlt hne12 (hπ hu1 hv2) (hπ hu2 hv1) (Or.inr ⟨h1, h2⟩)

end NonCrossing

section Chordal

/-- A graph `G` is chordal if every cycle of length ≥ 4 has a chord connecting two
non-consecutive vertices of the cycle. -/
def IsChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → 4 ≤ p.length →
    ∃ i j : Fin p.length, i.val + 1 < j.val ∧ ¬(i.val = 0 ∧ j.val + 1 = p.length) ∧
      G.Adj (p.getVert i.val) (p.getVert j.val)

lemma isChordal_bot {V : Type*} : IsChordal (⊥ : SimpleGraph V) := by
  intro u p hp hlen
  cases p with
  | nil => simp at hlen
  | cons hadj _ => exact hadj.elim

/-- Induced subgraph of a chordal graph is chordal. -/
lemma IsChordal.induce {V : Type*} {G : SimpleGraph V} (hG : IsChordal G) (S : Set V) :
    IsChordal (G.induce S) := by
  intro u p hp hlen
  let f : G.induce S →g G := (Embedding.induce S).toHom
  let q : G.Walk u.1 u.1 := p.map f
  have hq_len : q.length = p.length := p.length_map f
  have hq_cyc : q.IsCycle := hp.map (f := f) Subtype.val_injective
  obtain ⟨i, j, hij, hnot, hadj⟩ := hG q hq_cyc (hq_len ▸ hlen)
  refine ⟨⟨i.val, hq_len ▸ i.isLt⟩, ⟨j.val, hq_len ▸ j.isLt⟩, hij, ?_, ?_⟩
  · simpa [hq_len] using hnot
  · have hgi : q.getVert i.val = (p.getVert i.val).1 := Walk.getVert_map f p i.val
    have hgj : q.getVert j.val = (p.getVert j.val).1 := Walk.getVert_map f p j.val
    rw [hgi, hgj] at hadj
    exact hadj

/-- Helper: vertices at distinct indices `≤ p.length` of a path are distinct. -/
lemma walk_isPath_getVert_inj {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hnd : p.support.Nodup := hp.support_nodup
  have hlen : p.support.length = p.length + 1 := p.length_support
  have h1 : p.support[i]'(by omega) = p.getVert i := (Walk.getVert_eq_support_getElem p hi).symm
  have h2 : p.support[j]'(by omega) = p.getVert j := (Walk.getVert_eq_support_getElem p hj).symm
  have hfin : (⟨i, by omega⟩ : Fin p.support.length) = ⟨j, by omega⟩ :=
    (List.nodup_iff_injective_get.mp hnd) (by simpa [h1, h2] using heq)
  simpa using congrArg Fin.val hfin

/-- Helper: `k`-th edge of walk `p` is `s(p.getVert k, p.getVert (k + 1))`. -/
lemma walk_edges_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {k : ℕ} (hk : k < p.length) :
    p.edges[k]'(by simpa [Walk.length_edges] using hk) = s(p.getVert k, p.getVert (k + 1)) := by
  induction p generalizing k with
  | nil => simp at hk
  | @cons a b c hab p' ih =>
    cases k with
    | zero => simp
    | succ m =>
      simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih (by simp at hk; omega)

/-- Helper: closing a path `p : G.Walk u v` of length ≥ 2 with edge `u — v` gives a cycle. -/
lemma path_close_isCycle {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hlen : 2 ≤ p.length) (huv : G.Adj u v) :
    (Walk.cons huv p.reverse).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp.reverse, ?_⟩
  intro hmem
  rw [Walk.edges_reverse, List.mem_reverse] at hmem
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hmem
  rw [Walk.length_edges] at hk
  rw [walk_edges_getElem p hk] at he
  have hcases : (p.getVert k = u ∧ p.getVert (k + 1) = v) ∨
      (p.getVert k = v ∧ p.getVert (k + 1) = u) := by
    simpa [Sym2.eq_iff] using he
  have h0 : p.getVert 0 = u := Walk.getVert_zero p
  have hl : p.getVert p.length = v := Walk.getVert_length p
  rcases hcases with ⟨hku, hkv⟩ | ⟨hkv, hku⟩
  · have hk0 : k = 0 := walk_isPath_getVert_inj hp (by omega) (Nat.zero_le _) (hku.trans h0.symm)
    have hkl : k + 1 = p.length := walk_isPath_getVert_inj hp (by omega) le_rfl (hkv.trans hl.symm)
    omega
  · have hkl : k = p.length := walk_isPath_getVert_inj hp (by omega) le_rfl (hkv.trans hl.symm)
    omega

/-- Key structural lemma for chordal graphs: if `G.Adj u v` and there is a path `p` from `u`
to `v` of length ≥ 2, then `p` contains an internal vertex that is a common neighbor of `u` and `v`. -/
lemma IsChordal.exists_common_neighbor_of_path {V : Type*} {G : SimpleGraph V}
    (hG : IsChordal G) {u v : V} (huv : G.Adj u v) :
    ∀ n : ℕ, ∀ (p : G.Walk u v), p.IsPath → p.length = n → 2 ≤ n →
      ∃ w ∈ p.support, w ≠ u ∧ w ≠ v ∧ G.Adj u w ∧ G.Adj v w := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hlen hge2
    by_cases hn2 : n = 2
    · subst hn2
      cases p with
      | nil => simp at hlen
      | cons hadj1 p1 =>
        rename_i w
        cases p1 with
        | nil => simp at hlen
        | cons hadj2 p2 =>
          cases p2 with
          | nil =>
            refine ⟨w, by simp, G.ne_of_adj hadj1.symm, G.ne_of_adj hadj2, hadj1, hadj2.symm⟩
          | cons _ _ => simp at hlen
    · have hge3 : 3 ≤ n := by omega
      let c : G.Walk u u := Walk.cons huv p.reverse
      have hc_cyc : c.IsCycle := path_close_isCycle hp (by omega) huv
      have hc_len : c.length = n + 1 := by simp [c, hlen]
      obtain ⟨i, j, hij, hnot, hadj⟩ := hG c hc_cyc (by omega)
      have hc_get : ∀ t : ℕ, t ≤ n → c.getVert t =
          if t = 0 then p.getVert 0 else p.getVert (n + 1 - t) := by
        intro t ht
        cases t with
        | zero => simp [c]
        | succ k =>
          simp only [c, Walk.getVert_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
          have hrev := Walk.getVert_reverse p k
          simpa [hlen] using hrev
      have hi_le : i.val ≤ n := by omega
      have hj_le : j.val ≤ n := by omega
      have hex_chord : ∃ a b : ℕ, a + 2 ≤ b ∧ b ≤ n ∧ ¬(a = 0 ∧ b = n) ∧
          G.Adj (p.getVert a) (p.getVert b) := by
        by_cases hi0 : i.val = 0
        · refine ⟨0, n + 1 - j.val, by omega, by omega, by omega, ?_⟩
          have h1 : c.getVert i.val = p.getVert 0 := by
            simp [hi0, c]
          have h2 : c.getVert j.val = p.getVert (n + 1 - j.val) := by
            simpa [show j.val ≠ 0 by omega] using hc_get j.val hj_le
          rwa [h1, h2] at hadj
        · refine ⟨n + 1 - j.val, n + 1 - i.val, by omega, by omega, by omega, ?_⟩
          have h1 : c.getVert i.val = p.getVert (n + 1 - i.val) := by
            simpa [hi0] using hc_get i.val hi_le
          have h2 : c.getVert j.val = p.getVert (n + 1 - j.val) := by
            simpa [show j.val ≠ 0 by omega] using hc_get j.val hj_le
          rw [h1, h2] at hadj
          exact hadj.symm
      obtain ⟨a, b, hab, hbn, hnotab, hchord⟩ := hex_chord
      let va := p.getVert a
      let vb := p.getVert b
      have hva : va ∈ p.support := Walk.getVert_mem_support p a
      have hvb : vb ∈ p.support := Walk.getVert_mem_support p b
      let p1 : G.Walk u va := p.takeUntil va hva
      let p1b : G.Walk u vb := p.takeUntil vb hvb
      let p2 : G.Walk vb v := p.dropUntil vb hvb
      let p' : G.Walk u v := p1.append (Walk.cons hchord p2)
      have hp1_len : p1.length = a := by
        have hspec : p1.append (p.dropUntil va hva) = p := Walk.take_spec p hva
        have hget : p.getVert p1.length = va := by
          conv_lhs => rw [← hspec]
          rw [Walk.getVert_append]
          simp
        have hle : p1.length ≤ p.length := by
          have := congrArg Walk.length hspec
          rw [Walk.length_append] at this
          omega
        exact walk_isPath_getVert_inj hp hle (by omega) hget
      have htb_len : p1b.length = b := by
        have hspec : p1b.append p2 = p := Walk.take_spec p hvb
        have hget : p.getVert p1b.length = vb := by
          conv_lhs => rw [← hspec]
          rw [Walk.getVert_append]
          simp
        have hle : p1b.length ≤ p.length := by
          have := congrArg Walk.length hspec
          rw [Walk.length_append] at this
          omega
        exact walk_isPath_getVert_inj hp hle (by omega) hget
      have hp2_len : p2.length = n - b := by
        have hspec : p1b.append p2 = p := Walk.take_spec p hvb
        have hlen_eq := congrArg Walk.length hspec
        rw [Walk.length_append, htb_len, hlen] at hlen_eq
        omega
      have hp'_len : p'.length = a + 1 + (n - b) := by
        simp [p', hp1_len, hp2_len]; omega
      have hp'_path : p'.IsPath := by
        rw [Walk.isPath_def]
        have hsupp : p'.support = p1.support ++ p2.support := by
          simp [p', Walk.support_append]
        rw [hsupp, List.nodup_append]
        refine ⟨(hp.takeUntil hva).support_nodup, (hp.dropUntil hvb).support_nodup, ?_⟩
        intro x hx1 y hy2 hxy
        subst hxy
        obtain ⟨k₁, hk₁, hx1'⟩ := List.mem_iff_getElem.mp hx1
        obtain ⟨k₂, hk₂, hx2'⟩ := List.mem_iff_getElem.mp hy2
        rw [Walk.length_support, hp1_len] at hk₁
        rw [Walk.length_support, hp2_len] at hk₂
        have heq1 : p.getVert k₁ = x := by
          have hspec : p1.append (p.dropUntil va hva) = p := Walk.take_spec p hva
          conv_lhs => rw [← hspec]
          rw [Walk.getVert_append]
          by_cases hk1_lt : k₁ < p1.length
          · simp only [hk1_lt, ↓reduceIte]
            rw [Walk.getVert_eq_support_getElem p1 (le_of_lt hk1_lt)]
            exact hx1'
          · have hk1_eq : k₁ = p1.length := by omega
            simp only [hk1_eq, lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero]
            have hend : p1.getVert p1.length = va := Walk.getVert_length p1
            rw [Walk.getVert_eq_support_getElem p1 le_rfl] at hend
            exact hend.symm.trans (by simpa [hk1_eq] using hx1')
        have heq2 : p.getVert (b + k₂) = x := by
          have hspec : p1b.append p2 = p := Walk.take_spec p hvb
          conv_lhs => rw [← hspec]
          rw [Walk.getVert_append]
          have hnotlt : ¬ (b + k₂ < p1b.length) := by omega
          simp only [hnotlt, ↓reduceIte, show b + k₂ - p1b.length = k₂ by omega]
          rw [Walk.getVert_eq_support_getElem p2 (by omega)]
          exact hx2'
        have hk_eq := walk_isPath_getVert_inj hp (by omega) (by omega) (heq1.trans heq2.symm)
        omega
      have hp'_sub : ∀ w ∈ p'.support, w ∈ p.support := by
        intro w hw
        have hsupp : p'.support = p1.support ++ p2.support := by
          simp [p', Walk.support_append]
        rw [hsupp, List.mem_append] at hw
        rcases hw with hw1 | hw2
        · have hspec : p1.append (p.dropUntil va hva) = p := Walk.take_spec p hva
          rw [← hspec, Walk.support_append]
          exact List.mem_append_left _ hw1
        · have hspec : p1b.append p2 = p := Walk.take_spec p hvb
          rw [← hspec, Walk.support_append]
          cases htail : p2.support with
          | nil => exact (Walk.support_ne_nil p2 htail).elim
          | cons hd tl =>
            rw [htail] at hw2
            rcases List.mem_cons.mp hw2 with hwhd | htl
            · have hhd_eq : hd = vb := by
                have h0 : p2.support[0]'(by rw [htail]; simp) = vb := by
                  rw [← Walk.getVert_eq_support_getElem p2 (Nat.zero_le _), Walk.getVert_zero]
                simpa [htail] using h0
              rw [hwhd, hhd_eq]
              exact List.mem_append_left _ (Walk.end_mem_support p1b)
            · exact List.mem_append_right _ htl
      obtain ⟨w, hw, hwu, hwv, huw, hvw⟩ := ih p'.length (by omega) p' hp'_path rfl (by omega)
      exact ⟨w, hp'_sub w hw, hwu, hwv, huw, hvw⟩

/-- In a graph `G`, edge `uv` is a COG-bridge iff `u, v` are adjacent with 0 common neighbors. -/
def IsCOGBridge {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w, ¬(G.Adj u w ∧ G.Adj v w)

/-- In a graph `G`, edge `uv` is a side iff `u, v` are adjacent with at most 1 common neighbor. -/
def IsSide {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w₁ w₂, G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → G.Adj v w₂ → w₁ = w₂

lemma IsCOGBridge.symm {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : IsCOGBridge G u v) : IsCOGBridge G v u :=
  ⟨h.1.symm, fun w hw => h.2 w ⟨hw.2, hw.1⟩⟩

lemma IsSide.symm {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : IsSide G u v) : IsSide G v u :=
  ⟨h.1.symm, fun w₁ w₂ h1 h2 h3 h4 => h.2 w₁ w₂ h2 h1 h4 h3⟩

lemma IsCOGBridge.isSide {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : IsCOGBridge G u v) : IsSide G u v :=
  ⟨h.1, fun w₁ _ hu1 hv1 _ _ => (h.2 w₁ ⟨hu1, hv1⟩).elim⟩

/-- In a chordal graph, `IsCOGBridge G u v` is equivalent to `G.Adj u v ∧ G.IsBridge s(u, v)`. -/
lemma IsChordal.isCOGBridge_iff_isBridge {V : Type*} {G : SimpleGraph V}
    (hG : IsChordal G) {u v : V} :
    IsCOGBridge G u v ↔ G.Adj u v ∧ G.IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff]
  constructor
  · rintro ⟨huv, hno⟩
    refine ⟨huv, ?_⟩
    intro hreach
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    let q : G.Walk u v := p.mapLe (deleteEdges_le _)
    have hq_path : q.IsPath := hp.mapLe (deleteEdges_le _)
    have hq_len : 2 ≤ q.length := by
      cases p with
      | nil => exact (G.ne_of_adj huv rfl).elim
      | cons hadj p1 =>
        cases p1 with
        | nil =>
          exfalso
          rw [deleteEdges_adj] at hadj
          exact hadj.2 (Set.mem_singleton s(u, v))
        | cons _ _ => simp [q]
    obtain ⟨w, _, _, _, huw, hvw⟩ := hG.exists_common_neighbor_of_path huv q.length q hq_path rfl hq_len
    exact hno w ⟨huw, hvw⟩
  · rintro ⟨huv, hnot⟩
    refine ⟨huv, ?_⟩
    intro w ⟨huw, hvw⟩
    apply hnot
    have h1 : (G.deleteEdges {s(u, v)}).Adj u w := by
      rw [deleteEdges_adj]
      refine ⟨huw, ?_⟩
      intro heq
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨huv', _⟩
      · exact G.ne_of_adj hvw rfl
      · exact G.ne_of_adj huv huv'
    have h2 : (G.deleteEdges {s(u, v)}).Adj w v := by
      rw [deleteEdges_adj]
      refine ⟨hvw.symm, ?_⟩
      intro heq
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨_, huv'⟩
      · exact G.ne_of_adj huw rfl
      · exact G.ne_of_adj huv huv'.symm
    exact h1.reachable.trans h2.reachable

/-- Deleting any set of bridges from a chordal graph preserves chordality. -/
lemma IsChordal.deleteEdges_of_bridges {V : Type*} {G : SimpleGraph V}
    (hG : IsChordal G) (F : Set (Sym2 V)) (hF : ∀ e ∈ F, G.IsBridge e) :
    IsChordal (G.deleteEdges F) := by
  intro u p hp hlen
  let q : G.Walk u u := p.mapLe (deleteEdges_le _)
  have hq_cyc : q.IsCycle := hp.mapLe (deleteEdges_le _)
  have hq_len : q.length = p.length := p.length_map _
  obtain ⟨i, j, hij, hnot, hadj⟩ := hG q hq_cyc (hq_len ▸ hlen)
  have hgi : q.getVert i.val = p.getVert i.val := by simp [q, Walk.getVert_map]
  have hgj : q.getVert j.val = p.getVert j.val := by simp [q, Walk.getVert_map]
  rw [hgi, hgj] at hadj
  refine ⟨⟨i.val, hq_len ▸ i.isLt⟩, ⟨j.val, hq_len ▸ j.isLt⟩, hij, by simpa [hq_len] using hnot, ?_⟩
  rw [deleteEdges_adj]
  refine ⟨hadj, ?_⟩
  intro hmem
  have hbr : G.IsBridge s(p.getVert i.val, p.getVert j.val) := hF _ hmem
  rw [SimpleGraph.isBridge_iff] at hbr
  apply hbr
  have hreach_sub : ∀ k : ℕ, i.val ≤ k → k ≤ j.val →
      (G.deleteEdges {s(p.getVert i.val, p.getVert j.val)}).Reachable (p.getVert i.val) (p.getVert k) := by
    intro k hik hkj
    induction k with
    | zero =>
      have hi0 : i.val = 0 := by omega
      simp [hi0]
    | succ m ihm =>
      by_cases hm : i.val ≤ m
      · apply (ihm hm (by omega)).trans
        have hm_lt : m < p.length := by omega
        have he_del : (G.deleteEdges F).Adj (p.getVert m) (p.getVert (m + 1)) :=
          Walk.adj_getVert_succ p hm_lt
        rw [deleteEdges_adj] at he_del
        refine Adj.reachable ?_
        rw [deleteEdges_adj]
        refine ⟨he_del.1, ?_⟩
        intro heq
        rw [Set.mem_singleton_iff] at heq
        exact he_del.2 (heq ▸ hmem)
      · have heq : i.val = m + 1 := by omega
        rw [heq]
  exact hreach_sub j.val (by omega) le_rfl

end Chordal

section COG

/-- A Chordal Outerplanar Graph (COG). -/
def IsCOG {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsOuterplanar G ∧ IsChordal G

lemma IsCOG.isOuterplanar {V : Type*} [Fintype V] {G : SimpleGraph V} (h : IsCOG G) :
    IsOuterplanar G := h.1

lemma IsCOG.isChordal {V : Type*} [Fintype V] {G : SimpleGraph V} (h : IsCOG G) :
    IsChordal G := h.2

lemma isCOG_bot {V : Type*} [Fintype V] : IsCOG (⊥ : SimpleGraph V) :=
  ⟨isOuterplanar_bot, isChordal_bot⟩

lemma IsCOG.induce {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsCOG G)
    (S : Set V) [Fintype S] : IsCOG (G.induce S) :=
  ⟨hG.1.induce S, hG.2.induce S⟩

lemma IsCOG.deleteEdges_of_bridges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsCOG G) (F : Set (Sym2 V)) (hF : ∀ e ∈ F, G.IsBridge e) :
    IsCOG (G.deleteEdges F) :=
  ⟨hG.1.mono (deleteEdges_le _), hG.2.deleteEdges_of_bridges F hF⟩

/-- Graph `G` is supported on vertex set `S` if every edge has both endpoints in `S`. -/
def SupportedOn {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S

/-- Deleting all edges incident to vertex `x` (preserving the ambient vertex type `V`). -/
def deleteVert {V : Type*} (G : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ≠ x ∧ v ≠ x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _u h => G.ne_of_adj h.1 rfl⟩

lemma deleteVert_le {V : Type*} (G : SimpleGraph V) (x : V) : deleteVert G x ≤ G :=
  fun _ _ h => h.1

lemma IsCOG.deleteVert_isCOG {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsCOG G) (x : V) :
    IsCOG (deleteVert G x) := by
  refine ⟨hG.1.mono (deleteVert_le G x), ?_⟩
  intro u p hp hlen
  let q : G.Walk u u := p.mapLe (deleteVert_le G x)
  have hq_cyc : q.IsCycle := hp.mapLe (deleteVert_le G x)
  have hq_len : q.length = p.length := p.length_map _
  obtain ⟨i, j, hij, hnot, hadj⟩ := hG.2 q hq_cyc (hq_len ▸ hlen)
  have hgi : q.getVert i.val = p.getVert i.val := by simp [q, Walk.getVert_map]
  have hgj : q.getVert j.val = p.getVert j.val := by simp [q, Walk.getVert_map]
  rw [hgi, hgj] at hadj
  have hne : ∀ k : ℕ, k < p.length → p.getVert k ≠ x := by
    intro k hk
    exact (Walk.adj_getVert_succ p hk).2.1
  refine ⟨⟨i.val, hq_len ▸ i.isLt⟩, ⟨j.val, hq_len ▸ j.isLt⟩, hij, by simpa [hq_len] using hnot, ?_⟩
  exact ⟨hadj, hne i.val (hq_len ▸ i.isLt), hne j.val (hq_len ▸ j.isLt)⟩

/-- Deleting a common neighbor `x` of `u, v` from a COG turns `uv` into a side! -/
lemma IsCOG.isSide_deleteVert_of_common_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsCOG G) {u v x : V} (huv : G.Adj u v) (hux : G.Adj u x) (hvx : G.Adj v x) :
    IsSide (deleteVert G x) u v := by
  refine ⟨⟨huv, G.ne_of_adj hux, G.ne_of_adj hvx⟩, ?_⟩
  intro w₁ w₂ hu1 hv1 hu2 hv2
  have h3 := hG.1.common_neighbors_le_two (G.ne_of_adj huv) hu1.1 hv1.1 hu2.1 hv2.1 hux hvx
  rcases h3 with h | h | h
  · exact h
  · exact (hu1.2.2 h).elim
  · exact (hu2.2.2 h).elim

/-- Any graph `G` supported on `S` is connected on `S`. -/
def ConnectedOn {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v

/-- `G` has exactly 2 connected components on `S`, separating `b1` and `bq`. -/
def HasTwoCompsSep {V : Type*} (G : SimpleGraph V) (S : Set V) (b1 bq : V) : Prop :=
  b1 ∈ S ∧ bq ∈ S ∧ ¬ G.Reachable b1 bq ∧ ∀ v ∈ S, G.Reachable v b1 ∨ G.Reachable v bq

/-- Helper: cyclic shift of a non-crossing `Fin n` bijection to put `u` at `0`. -/
lemma nonCrossing_shift_to_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsOuterplanar G) (u : V) :
    ∃ π : V ≃ Fin (Fintype.card V), π u = ⟨0, Fintype.card_pos_iff.mpr ⟨u⟩⟩ ∧
      ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → ¬ Crosses (π a) (π b) (π c) (π d) := by
  rcases hG with ⟨π, hπ⟩
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨u⟩
  let k := (π u).val
  have hk : k < n := (π u).isLt
  let shiftFun : Fin n → Fin n := fun x =>
    ⟨if k ≤ x.val then x.val - k else x.val + n - k, by split_ifs <;> omega⟩
  let shiftInv : Fin n → Fin n := fun y =>
    ⟨if y.val + k < n then y.val + k else y.val + k - n, by split_ifs <;> omega⟩
  let shiftEquiv : Fin n ≃ Fin n :=
    { toFun := shiftFun
      invFun := shiftInv
      left_inv := fun x => by
        ext; dsimp [shiftFun, shiftInv]; have := x.isLt; split_ifs <;> omega
      right_inv := fun y => by
        ext; dsimp [shiftFun, shiftInv]; have := y.isLt; split_ifs <;> omega }
  refine ⟨π.trans shiftEquiv, ?_, ?_⟩
  · ext; simp [shiftEquiv, shiftFun, k]
  · intro a b c d hab hcd hcr
    apply hπ hab hcd
    exact (crosses_shift (le_of_lt hk) (π a).isLt (π b).isLt (π c).isLt (π d).isLt).mp hcr

/-- Helper: reflection of a non-crossing `Fin n` bijection keeping `0` fixed and reversing `1..n-1`. -/
lemma nonCrossing_reflect_fix_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    {π : V ≃ Fin (Fintype.card V)}
    (hπ : ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → ¬ Crosses (π a) (π b) (π c) (π d)) :
    let n := Fintype.card V
    let refl : Fin n ≃ Fin n :=
      { toFun := fun x => ⟨if x.val = 0 then 0 else n - x.val, by have := x.isLt; split_ifs <;> omega⟩
        invFun := fun x => ⟨if x.val = 0 then 0 else n - x.val, by have := x.isLt; split_ifs <;> omega⟩
        left_inv := fun x => by ext; dsimp; have := x.isLt; split_ifs <;> omega
        right_inv := fun x => by ext; dsimp; have := x.isLt; split_ifs <;> omega }
    ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d →
      ¬ Crosses ((π.trans refl) a) ((π.trans refl) b) ((π.trans refl) c) ((π.trans refl) d) := by
  intro n refl a b c d hab hcd hcr
  apply hπ hab hcd
  exact (crosses_refl_fix_zero (π a).isLt (π b).isLt (π c).isLt (π d).isLt).mp hcr

/-- Every walk from `a` to `b` in `G` whose start satisfies `P` and end satisfies `¬ P`
contains an edge `(x, y)` with `P x` and `¬ P y`. -/
lemma walk_exists_crossing_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (P : V → Prop) [DecidablePred P] (hu : P u) (hv : ¬ P v) :
    ∃ x y, x ∈ w.support ∧ y ∈ w.support ∧ G.Adj x y ∧ P x ∧ ¬ P y := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons a b c hab w' ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hx, hy, hxy, hPx, hPy⟩ := ih hb hv
      exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxy, hPx, hPy⟩
    · exact ⟨a, b, List.mem_cons_self .., List.mem_cons_of_mem _ w'.start_mem_support, hab, hu, hb⟩

/-- Fundamental Side-Ordering Theorem: If `G` is a COG and `IsSide G u v`, then `G` admits
a non-crossing embedding `π : V ↪ ℕ` with `π u = 0` and `π v = 1`. -/
theorem IsCOG.side_has_adjacent_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsCOG G) {u v : V} (hside : IsSide G u v) :
    ∃ π : V ↪ ℕ, IsNonCrossing G π ∧ π u = 0 ∧ π v = 1 := by
  classical
  obtain ⟨π0, hπ0_u, hπ0_nc⟩ := nonCrossing_shift_to_zero hG.1 u
  let n := Fintype.card V
  have hne_uv : u ≠ v := G.ne_of_adj hside.1
  have build_from_clean :
      ∀ (π : V ≃ Fin n), π u = ⟨0, Fintype.card_pos_iff.mpr ⟨u⟩⟩ →
        (∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → ¬ Crosses (π a) (π b) (π c) (π d)) →
        (¬ ∃ (p : G.Walk u v), p.IsPath ∧ 2 ≤ p.length ∧
            ∀ w ∈ p.support, w ≠ u → w ≠ v → 0 < (π w).val ∧ (π w).val < (π v).val) →
        ∃ σ : V ↪ ℕ, IsNonCrossing G σ ∧ σ u = 0 ∧ σ v = 1 := by
    intro π hπu hπnc hnoL
    let p := (π v).val
    have hvu : (π u).val = 0 := congrArg Fin.val hπu
    have hp_pos : 0 < p := by
      have hne : π v ≠ π u := fun h => hne_uv (π.injective h.symm)
      have : (π v).val ≠ 0 := fun h0 => hne (Fin.ext (h0.trans hvu.symm))
      omega
    have hp_lt : p < n := (π v).isLt
    let L : Set V := { x | 0 < (π x).val ∧ (π x).val < p }
    let R : Set V := { x | p < (π x).val }
    have hno_LR : ∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y := by
      intro x hx y hy hxy
      apply hπnc hside.1 hxy
      have hyR : p < (π y).val := hy
      rcases hx with ⟨hx1, hx2⟩
      unfold Crosses; omega
    let G_L : SimpleGraph ({ x : V // x ∈ ({u} ∪ L : Set V) }) := G.induce ({u} ∪ L)
    have hu_mem : u ∈ ({u} ∪ L : Set V) := Or.inl rfl
    let UL : Finset V := Finset.univ.filter fun x =>
      ∃ hx : x ∈ L, SimpleGraph.Reachable G_L ⟨u, hu_mem⟩ ⟨x, Or.inr hx⟩
    have hno_UL_v : ∀ x ∈ UL, ¬ G.Adj x v := by
      intro x hx hxv
      simp only [UL, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨hxL, hreach⟩
      obtain ⟨w, hw⟩ := hreach.exists_isPath
      let wG : G.Walk u x := w.map (Embedding.induce _).toHom
      have hwG_path : wG.IsPath := hw.map (f := (Embedding.induce _).toHom) Subtype.val_injective
      have hwG_sup : wG.support = w.support.map Subtype.val := Walk.support_map _ w
      have hv_not : v ∉ wG.support := by
        intro hvmem
        rw [hwG_sup] at hvmem
        obtain ⟨⟨z, hz⟩, _, hzv⟩ := List.mem_map.mp hvmem
        dsimp at hzv; subst hzv
        rcases hz with rfl | hzL
        · exact hne_uv rfl
        · exact absurd hzL.2 (lt_irrefl p)
      let full : G.Walk u v := wG.concat hxv
      have hfull_path : full.IsPath := hwG_path.concat hv_not hxv
      have hfull_len : 2 ≤ full.length := by
        have hxne : x ≠ u := fun h => by subst h; have := hxL.1; omega
        have hwpos : 1 ≤ wG.length := by
          cases wG with
          | nil => exact (hxne rfl).elim
          | cons _ _ => simp
        simp [full]; omega
      apply hnoL
      refine ⟨full, hfull_path, hfull_len, ?_⟩
      intro z hz hzu hzv
      have hz' : z ∈ wG.support := by
        rw [Walk.support_concat, List.mem_append] at hz
        rcases hz with h | h
        · exact h
        · exact (hzv (List.mem_singleton.mp h)).elim
      rw [hwG_sup] at hz'
      obtain ⟨⟨z', hz'm⟩, _, rfl⟩ := List.mem_map.mp hz'
      rcases hz'm with rfl | hz'L
      · exact (hzu rfl).elim
      · exact hz'L
    let kSet : Finset ℕ := insert 0 (UL.image (fun x => (π x).val))
    let k : ℕ := kSet.max' (Finset.insert_nonempty 0 _)
    have hk_ge : ∀ x ∈ UL, (π x).val ≤ k := fun x hx =>
      Finset.le_max' kSet _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
    have hk_lt_p : k < p := by
      have hk_mem := Finset.max'_mem kSet (Finset.insert_nonempty 0 _)
      simp only [kSet, Finset.mem_insert, Finset.mem_image] at hk_mem
      rcases hk_mem with hk0 | ⟨z, hz, hzk⟩
      · change kSet.max' _ < p; rw [hk0]; exact hp_pos
      · simp only [UL, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have : (π z).val < p := hz.1.2
        change kSet.max' _ < p; rw [← hzk]; exact this
    have hzMax : 0 < k → ∃ z ∈ UL, (π z).val = k := by
      intro hkpos
      have hk_mem := Finset.max'_mem kSet (Finset.insert_nonempty 0 _)
      simp only [kSet, Finset.mem_insert, Finset.mem_image] at hk_mem
      rcases hk_mem with hk0 | ⟨z, hz, hzk⟩
      · change 0 < kSet.max' _ at hkpos; rw [hk0] at hkpos; omega
      · exact ⟨z, hz, hzk⟩
    let L1 : Set V := { x | x ∈ L ∧ (π x).val ≤ k }
    let L2 : Set V := { x | x ∈ L ∧ k < (π x).val }
    have hno_u_L2 : ∀ x ∈ L2, ¬ G.Adj u x := by
      intro x ⟨hxL, hxk⟩ hux
      have hxUL : x ∈ UL := by
        simp only [UL, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxL, Adj.reachable hux⟩
      have := hk_ge x hxUL
      omega
    have arch_over : ∀ x ∈ L1, x ∉ UL →
        ∃ a b : V, G.Adj a b ∧ (π a).val < (π x).val ∧ (π x).val < (π b).val ∧ (π b).val ≤ k := by
      intro x ⟨hxL, hxk⟩ hxnot
      have hkpos : 0 < k := by
        have := hxL.1; omega
      obtain ⟨z, hzUL, hzk⟩ := hzMax hkpos
      have hxz : (π x).val < k := by
        have hne : x ≠ z := fun h => hxnot (h ▸ hzUL)
        have hne' : (π x).val ≠ (π z).val := fun h => hne (π.injective (Fin.ext h))
        omega
      simp only [UL, Finset.mem_filter, Finset.mem_univ, true_and] at hzUL
      rcases hzUL with ⟨hzL, hreach⟩
      obtain ⟨w⟩ := hreach
      let P : { y : V // y ∈ ({u} ∪ L : Set V) } → Prop := fun y => (π y.1).val < (π x).val
      have hPu : P ⟨u, hu_mem⟩ := by
        show (π u).val < (π x).val
        rw [hvu]; exact hxL.1
      have hPz : ¬ P ⟨z, Or.inr hzL⟩ := by
        show ¬ ((π z).val < (π x).val); omega
      obtain ⟨a, b, _, hb_sup, hab, hPa, hPb⟩ := walk_exists_crossing_edge w P hPu hPz
      have hb_in_UL : b.1 ∈ UL := by
        simp only [UL, Finset.mem_filter, Finset.mem_univ, true_and]
        have hbL : b.1 ∈ L := by
          rcases b.2 with hbu | hbL
          · exfalso; apply hPb
            show (π b.1).val < (π x).val
            rw [Set.mem_singleton_iff.mp hbu, hvu]; exact hxL.1
          · exact hbL
        refine ⟨hbL, ⟨w.takeUntil b hb_sup⟩⟩
      have hb_ne_x : b.1 ≠ x := fun h => hxnot (h ▸ hb_in_UL)
      have hb_val_ne : (π b.1).val ≠ (π x).val := fun h => hb_ne_x (π.injective (Fin.ext h))
      have hPa' : (π a.1).val < (π x).val := hPa
      have hPb' : ¬ ((π b.1).val < (π x).val) := hPb
      exact ⟨a.1, b.1, hab, hPa', by omega, hk_ge b.1 hb_in_UL⟩
    have hno_v_L1 : ∀ x ∈ L1, ¬ G.Adj v x := by
      intro x hxL1 hvx
      by_cases hxUL : x ∈ UL
      · exact hno_UL_v x hxUL hvx.symm
      · obtain ⟨a, b, hab, h1, h2, h3⟩ := arch_over x hxL1 hxUL
        apply hπnc hab hvx
        unfold Crosses; omega
    have hno_L1_L2 : ∀ x ∈ L1, ∀ y ∈ L2, ¬ G.Adj x y := by
      intro x hxL1 y ⟨hyL, hyk⟩ hxy
      by_cases hxUL : x ∈ UL
      · have hyUL : y ∈ UL := by
          simp only [UL, Finset.mem_filter, Finset.mem_univ, true_and] at hxUL ⊢
          exact ⟨hyL, hxUL.2.trans (Adj.reachable hxy)⟩
        have := hk_ge y hyUL
        omega
      · obtain ⟨a, b, hab, h1, h2, h3⟩ := arch_over x hxL1 hxUL
        apply hπnc hab hxy
        unfold Crosses; omega
    let σFun : V → ℕ := fun x =>
      if x = u then 0
      else if x = v then 1
      else if (π x).val ≤ k then (π x).val + n + 2
      else (π x).val + 2
    have hσ_range : ∀ x : V,
        (x = u ∧ σFun x = 0) ∨
        (x = v ∧ σFun x = 1) ∨
        (x ≠ u ∧ x ≠ v ∧ (π x).val ≤ k ∧ σFun x = (π x).val + n + 2 ∧ n + 2 < σFun x) ∨
        (x ≠ u ∧ x ≠ v ∧ k < (π x).val ∧ σFun x = (π x).val + 2 ∧ 2 ≤ σFun x ∧ σFun x < n + 2) := by
      intro x
      by_cases hxu : x = u
      · exact Or.inl ⟨hxu, by simp [σFun, hxu]⟩
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl ⟨hxv, by simp [σFun, hxv, hne_uv.symm]⟩)
        · have hx0 : 0 < (π x).val := by
            have : (π x).val ≠ 0 := fun h0 => hxu (π.injective (Fin.ext (h0.trans hvu.symm)))
            omega
          have hxlt := (π x).isLt
          by_cases hxk : (π x).val ≤ k
          · refine Or.inr (Or.inr (Or.inl ⟨hxu, hxv, hxk, by simp [σFun, hxu, hxv, hxk], ?_⟩))
            simp [σFun, hxu, hxv, hxk]; omega
          · refine Or.inr (Or.inr (Or.inr ⟨hxu, hxv, by omega, by simp [σFun, hxu, hxv, hxk], ?_, ?_⟩))
            · simp [σFun, hxu, hxv, hxk]
            · simp [σFun, hxu, hxv, hxk, hxlt]
    have hσ_inj : Function.Injective σFun := by
      intro x y hxy
      rcases hσ_range x with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨_, _, _, hx, hx1⟩ | ⟨_, _, _, hx, hx1, hx2⟩ <;>
      rcases hσ_range y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨_, _, _, hy, hy1⟩ | ⟨_, _, _, hy, hy1, hy2⟩
      all_goals
        first
        | rfl
        | (have : (π x).val = (π y).val := by omega
           exact π.injective (Fin.ext this))
    refine ⟨⟨σFun, hσ_inj⟩, ?_, by simp [σFun], by simp [σFun, hne_uv.symm]⟩
    let S1 : Set V := {u} ∪ L1
    let S2 : Set V := {v} ∪ L2
    let S3 : Set V := {u, v} ∪ R
    have hσ_u : σFun u = 0 := by simp [σFun]
    have hσ_v : σFun v = 1 := by simp [σFun, hne_uv.symm]
    have hσ_L1 : ∀ x ∈ L1, σFun x = (π x).val + n + 2 := fun x ⟨hxL, hxk⟩ => by
      have h1 : x ≠ u := fun h => by subst h; have := hxL.1; omega
      have h2 : x ≠ v := fun h => by subst h; have := hxL.2; omega
      simp [σFun, h1, h2, hxk]
    have hσ_L2 : ∀ x ∈ L2, σFun x = (π x).val + 2 := fun x ⟨hxL, hxk⟩ => by
      have h1 : x ≠ u := fun h => by subst h; have := hxL.1; omega
      have h2 : x ≠ v := fun h => by subst h; have := hxL.2; omega
      simp [σFun, h1, h2, show ¬((π x).val ≤ k) by omega]
    have hσ_R : ∀ x ∈ R, σFun x = (π x).val + 2 := fun x hxR => by
      have hxR' : p < (π x).val := hxR
      have h1 : x ≠ u := fun h => by subst h; omega
      have h2 : x ≠ v := fun h => by subst h; omega
      simp [σFun, h1, h2, show ¬((π x).val ≤ k) by omega]
    have hB1 : ∀ x ∈ S1, σFun x = 0 ∨ n + 2 < σFun x := fun x hx => by
      rcases hx with rfl | hx1
      · exact Or.inl hσ_u
      · right; rw [hσ_L1 x hx1]; have := hx1.1.1; omega
    have hB2 : ∀ x ∈ S2, σFun x = 1 ∨ (k + 2 < σFun x ∧ σFun x < p + 2) := fun x hx => by
      rcases hx with rfl | hx2
      · exact Or.inl hσ_v
      · right; rw [hσ_L2 x hx2]; have := hx2.1.2; have := hx2.2; omega
    have hB3 : ∀ x ∈ S3, σFun x = 0 ∨ σFun x = 1 ∨ (p + 2 < σFun x ∧ σFun x < n + 2) := fun x hx => by
      rcases hx with (rfl | rfl) | hxR
      · exact Or.inl hσ_u
      · exact Or.inr (Or.inl hσ_v)
      · right; right; rw [hσ_R x hxR]; have : p < (π x).val := hxR; have := (π x).isLt; omega
    have hord1 : ∀ x ∈ S1, ∀ y ∈ S1, σFun x < σFun y ↔ (π x).val < (π y).val := by
      intro x hx y hy
      rcases hx with rfl | hx1 <;> rcases hy with rfl | hy1
      · simp
      · rw [hσ_u, hσ_L1 y hy1, hvu]; have := hy1.1.1; omega
      · rw [hσ_u, hσ_L1 x hx1, hvu]; have := hx1.1.1; omega
      · rw [hσ_L1 x hx1, hσ_L1 y hy1]; omega
    have hord3 : ∀ x ∈ S3, ∀ y ∈ S3, σFun x < σFun y ↔ (π x).val < (π y).val := by
      intro x hx y hy
      rcases hx with (rfl | rfl) | hxR <;> rcases hy with (rfl | rfl) | hyR
      · simp
      · rw [hσ_u, hσ_v, hvu]; omega
      · rw [hσ_u, hσ_R y hyR, hvu]; have : p < (π y).val := hyR; omega
      · rw [hσ_u, hσ_v, hvu]; omega
      · simp
      · rw [hσ_v, hσ_R y hyR]; have : p < (π y).val := hyR; omega
      · rw [hσ_R x hxR, hσ_u, hvu]; have : p < (π x).val := hxR; omega
      · rw [hσ_R x hxR, hσ_v]; have : p < (π x).val := hxR; omega
      · rw [hσ_R x hxR, hσ_R y hyR]; omega
    have hnc_S2 : ∀ a b c d : V, a ∈ S2 → b ∈ S2 → c ∈ S2 → d ∈ S2 →
        Crosses (σFun a) (σFun b) (σFun c) (σFun d) → Crosses (π a) (π b) (π c) (π d) := by
      intro a b c d ha hb hc hd hcr
      let sh : V → ℕ := fun x => if p ≤ (π x).val then (π x).val - p else (π x).val + n - p
      have hsh_v : sh v = 0 := by simp [sh, p]
      have hord2 : ∀ x ∈ S2, ∀ y ∈ S2, σFun x < σFun y ↔ sh x < sh y := by
        intro x hx y hy
        rcases hx with rfl | hx2 <;> rcases hy with rfl | hy2
        · simp
        · rw [hσ_v, hσ_L2 y hy2, hsh_v]
          have h1 := hy2.1.1; have h2 := hy2.1.2; dsimp only [sh]
          simp only [show ¬(p ≤ (π y).val) by omega, ↓reduceIte]; omega
        · rw [hσ_v, hσ_L2 x hx2, hsh_v]
          have h1 := hx2.1.1; have h2 := hx2.1.2; dsimp only [sh]
          simp only [show ¬(p ≤ (π x).val) by omega, ↓reduceIte]; omega
        · rw [hσ_L2 x hx2, hσ_L2 y hy2]
          have h1 := hx2.1.2; have h2 := hy2.1.2; dsimp only [sh]
          simp only [show ¬(p ≤ (π x).val) by omega, show ¬(p ≤ (π y).val) by omega, ↓reduceIte]; omega
      have hcr_sh := (crosses_iff_order_equiv hord2 ha hb hc hd).mp hcr
      exact (crosses_shift (le_of_lt hp_lt) (π a).isLt (π b).isLt (π c).isLt (π d).isLt).mp hcr_sh
    have hcls : ∀ x : V, x = u ∨ x = v ∨ x ∈ L1 ∨ x ∈ L2 ∨ x ∈ R := by
      intro x
      by_cases h1 : x = u
      · exact Or.inl h1
      · by_cases h2 : x = v
        · exact Or.inr (Or.inl h2)
        · have hx0 : 0 < (π x).val := by
            have : (π x).val ≠ 0 := fun h0 => h1 (π.injective (Fin.ext (h0.trans hvu.symm)))
            omega
          have hxp : (π x).val ≠ p := fun hp' => h2 (π.injective (Fin.ext hp'))
          by_cases hlt : (π x).val < p
          · by_cases hle : (π x).val ≤ k
            · exact Or.inr (Or.inr (Or.inl ⟨⟨hx0, hlt⟩, hle⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hx0, hlt⟩, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by show p < (π x).val; omega))))
    have hedge : ∀ x y : V, G.Adj x y →
        ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∨
        (x ∈ S1 ∧ y ∈ S1) ∨ (x ∈ S2 ∧ y ∈ S2) ∨ (x ∈ S3 ∧ y ∈ S3) := by
      intro x y hxy
      rcases hcls x with rfl | rfl | hx1 | hx2 | hxR <;>
      rcases hcls y with rfl | rfl | hy1 | hy2 | hyR
      all_goals
        first
        | exact (G.ne_of_adj hxy rfl).elim
        | exact (hno_u_L2 _ hy2 hxy).elim
        | exact (hno_u_L2 _ hx2 hxy.symm).elim
        | exact (hno_v_L1 _ hy1 hxy).elim
        | exact (hno_v_L1 _ hx1 hxy.symm).elim
        | exact (hno_L1_L2 _ hx1 _ hy2 hxy).elim
        | exact (hno_L1_L2 _ hy1 _ hx2 hxy.symm).elim
        | exact (hno_LR _ hx1.1 _ hyR hxy).elim
        | exact (hno_LR _ hy1.1 _ hxR hxy.symm).elim
        | exact (hno_LR _ hx2.1 _ hyR hxy).elim
        | exact (hno_LR _ hy2.1 _ hxR hxy.symm).elim
        | exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inl ⟨Or.inl rfl, Or.inr hy1⟩)
        | exact Or.inr (Or.inl ⟨Or.inr hx1, Or.inl rfl⟩)
        | exact Or.inr (Or.inl ⟨Or.inr hx1, Or.inr hy1⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr hy2⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨Or.inr hx2, Or.inl rfl⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨Or.inr hx2, Or.inr hy2⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨Or.inl (Or.inl rfl), Or.inr hyR⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨Or.inl (Or.inr rfl), Or.inr hyR⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨Or.inr hxR, Or.inl (Or.inl rfl)⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨Or.inr hxR, Or.inl (Or.inr rfl)⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨Or.inr hxR, Or.inr hyR⟩))
    intro a b c d hab hcd hcr
    change Crosses (σFun a) (σFun b) (σFun c) (σFun d) at hcr
    have htype0 : ∀ x y z w : V, ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
        ¬ Crosses (σFun x) (σFun y) (σFun z) (σFun w) := by
      intro x y z w hxy hcr'
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rw [hσ_u, hσ_v] at hcr'; unfold Crosses at hcr'; omega)
    rcases hedge a b hab with hab0 | ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩ | ⟨ha3, hb3⟩
    · exact htype0 a b c d hab0 hcr
    · rcases hedge c d hcd with hcd0 | ⟨hc1, hd1⟩ | ⟨hc2, hd2⟩ | ⟨hc3, hd3⟩
      · exact htype0 c d a b hcd0 ((crosses_comm ..).mp hcr)
      · exact hπnc hab hcd ((crosses_iff_order_equiv hord1 ha1 hb1 hc1 hd1).mp hcr)
      · have := hB1 a ha1; have := hB1 b hb1; have := hB2 c hc2; have := hB2 d hd2
        unfold Crosses at hcr; omega
      · have := hB1 a ha1; have := hB1 b hb1; have := hB3 c hc3; have := hB3 d hd3
        unfold Crosses at hcr; omega
    · rcases hedge c d hcd with hcd0 | ⟨hc1, hd1⟩ | ⟨hc2, hd2⟩ | ⟨hc3, hd3⟩
      · exact htype0 c d a b hcd0 ((crosses_comm ..).mp hcr)
      · have := hB2 a ha2; have := hB2 b hb2; have := hB1 c hc1; have := hB1 d hd1
        unfold Crosses at hcr; omega
      · exact hπnc hab hcd (hnc_S2 a b c d ha2 hb2 hc2 hd2 hcr)
      · have := hB2 a ha2; have := hB2 b hb2; have := hB3 c hc3; have := hB3 d hd3
        unfold Crosses at hcr; omega
    · rcases hedge c d hcd with hcd0 | ⟨hc1, hd1⟩ | ⟨hc2, hd2⟩ | ⟨hc3, hd3⟩
      · exact htype0 c d a b hcd0 ((crosses_comm ..).mp hcr)
      · have := hB3 a ha3; have := hB3 b hb3; have := hB1 c hc1; have := hB1 d hd1
        unfold Crosses at hcr; omega
      · have := hB3 a ha3; have := hB3 b hb3; have := hB2 c hc2; have := hB2 d hd2
        unfold Crosses at hcr; omega
      · exact hπnc hab hcd ((crosses_iff_order_equiv hord3 ha3 hb3 hc3 hd3).mp hcr)
  by_cases hL : ∃ (p : G.Walk u v), p.IsPath ∧ 2 ≤ p.length ∧
      ∀ w ∈ p.support, w ≠ u → w ≠ v → 0 < (π0 w).val ∧ (π0 w).val < (π0 v).val
  · obtain ⟨pL, hpL_path, hpL_len, hpL_in⟩ := hL
    obtain ⟨wL, hwL_mem, hwLu, hwLv, huwL, hvwL⟩ :=
      hG.2.exists_common_neighbor_of_path hside.1 pL.length pL hpL_path rfl hpL_len
    have hwL_bounds := hpL_in wL hwL_mem hwLu hwLv
    let refl : Fin n ≃ Fin n :=
      { toFun := fun x => ⟨if x.val = 0 then 0 else n - x.val, by have := x.isLt; split_ifs <;> omega⟩
        invFun := fun x => ⟨if x.val = 0 then 0 else n - x.val, by have := x.isLt; split_ifs <;> omega⟩
        left_inv := fun x => by ext; dsimp; have := x.isLt; split_ifs <;> omega
        right_inv := fun x => by ext; dsimp; have := x.isLt; split_ifs <;> omega }
    let π1 := π0.trans refl
    have hπ1_u : π1 u = ⟨0, Fintype.card_pos_iff.mpr ⟨u⟩⟩ := by
      ext; simp [π1, refl, hπ0_u]
    have hπ1_nc := nonCrossing_reflect_fix_zero hπ0_nc
    apply build_from_clean π1 hπ1_u hπ1_nc
    rintro ⟨pR, hpR_path, hpR_len, hpR_in⟩
    obtain ⟨wR, hwR_mem, hwRu, hwRv, huwR, hvwR⟩ :=
      hG.2.exists_common_neighbor_of_path hside.1 pR.length pR hpR_path rfl hpR_len
    have hwR_bounds := hpR_in wR hwR_mem hwRu hwRv
    have heq := hside.2 wL wR huwL hvwL huwR hvwR
    subst heq
    have h1 := (π0 wL).isLt
    have h2 := (π0 v).isLt
    dsimp [π1, refl] at hwR_bounds
    split_ifs at hwR_bounds <;> omega
  · exact build_from_clean π0 hπ0_u hπ0_nc hL

end COG

section Gluing

/-- Any finite `V ↪ ℕ` has an upper bound `M` with `∀ x, π x < M`. -/
lemma emb_nat_bdd {V : Type*} [Fintype V] (π : V ↪ ℕ) : ∃ M : ℕ, 0 < M ∧ ∀ x : V, π x < M := by
  classical
  refine ⟨1 + (Finset.univ.image π).sup id, by omega, ?_⟩
  intro x
  have hle : π x ≤ (Finset.univ.image π).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem π (Finset.mem_univ x))
  omega

/-- Shift a `V ↪ ℕ` non-crossing embedding so that a chosen vertex `u` maps to `0`. -/
lemma nonCrossing_emb_shift_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsOuterplanar G) (u : V) :
    ∃ π : V ↪ ℕ, IsNonCrossing G π ∧ π u = 0 := by
  obtain ⟨π, hπu, hπnc⟩ := nonCrossing_shift_to_zero hG u
  refine ⟨π.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩, ?_, ?_⟩
  · intro a b c d hab hcd
    exact hπnc hab hcd
  · simp [hπu]

/-- Helper: subwalk along `p` from index `a` to index `b` (`a ≤ b ≤ p.length`). -/
lemma walk_subwalk_indices {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hbl : b ≤ p.length) :
    ∃ w : G.Walk (p.getVert a) (p.getVert b),
      ∀ x ∈ w.support, ∃ t, a ≤ t ∧ t ≤ b ∧ p.getVert t = x := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact ⟨Walk.nil, fun x hx => ⟨0, le_rfl, le_rfl, by simpa using (List.mem_singleton.mp hx).symm⟩⟩
  | succ m ih =>
    by_cases ham : a ≤ m
    · obtain ⟨w, hw⟩ := ih ham (by omega)
      refine ⟨w.concat (Walk.adj_getVert_succ p (by omega)), ?_⟩
      intro x hx
      rw [Walk.support_concat, List.mem_append] at hx
      rcases hx with h1' | h2'
      · obtain ⟨t, ht1, ht2, htx⟩ := hw x h1'
        exact ⟨t, ht1, by omega, htx⟩
      · exact ⟨m + 1, by omega, le_rfl, (List.mem_singleton.mp h2').symm⟩
    · have heq : a = m + 1 := by omega
      subst heq
      exact ⟨Walk.nil, fun x hx => ⟨m + 1, le_rfl, le_rfl, by simpa using (List.mem_singleton.mp hx).symm⟩⟩

/-- Helper: distinct indices `< p.length` in a cycle map to distinct vertices. -/
lemma cycle_getVert_inj {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) {a b : ℕ}
    (ha : a < p.length) (hb : b < p.length) (heq : p.getVert a = p.getVert b) : a = b := by
  have hnd := hp.support_nodup
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hshift : ∀ (t : ℕ) (ht : t < p.length),
      p.support.tail[t]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (t + 1) := by
    intro t ht
    rw [List.getElem_tail]
    exact (Walk.getVert_eq_support_getElem p (by omega)).symm
  let idx : ℕ → Fin p.support.tail.length := fun t =>
    if ht : t = 0 then ⟨p.length - 1, by rw [List.length_tail, Walk.length_support]; omega⟩
    else ⟨min (t - 1) (p.length - 1), by rw [List.length_tail, Walk.length_support]; omega⟩
  have hidx : ∀ (t : ℕ) (ht : t < p.length), p.support.tail.get (idx t) = p.getVert t := by
    intro t ht
    dsimp [idx]
    split_ifs with h0
    · subst h0
      simp only [hshift (p.length - 1) (by omega),
        show p.length - 1 + 1 = p.length by omega, Walk.getVert_length, Walk.getVert_zero]
    · have hmin : min (t - 1) (p.length - 1) = t - 1 := by omega
      simp only [hmin, hshift (t - 1) (by omega), show t - 1 + 1 = t by omega]
  have hfin := (List.nodup_iff_injective_get.mp hnd) ((hidx a ha).trans (heq.trans (hidx b hb).symm))
  have hval := congrArg Fin.val hfin
  dsimp only [idx] at hval
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · exact ha0.trans hb0.symm
  · simp only [ha0, hb0, ↓reduceDIte] at hval; omega
  · simp only [ha0, hb0, ↓reduceDIte] at hval; omega
  · simp only [ha0, hb0, ↓reduceDIte] at hval; omega

/-- Helper: if `G1` is supported on `S1`, `G2` is supported on `S2`, and `S1 ∩ S2 ⊆ {v}`,
then any walk in `G1 ⊔ G2` from `S1 \ {v}` to `S2 \ {v}` must pass through `v`. -/
lemma walk_sup_inter_singleton_mem {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 ⊆ {v})
    {a b : V} (ha : a ∈ S1 ∧ a ≠ v) (hb : b ∈ S2 ∧ b ≠ v) (w : (G1 ⊔ G2).Walk a b) :
    v ∈ w.support := by
  induction w with
  | nil =>
    exact (ha.2 (Set.mem_singleton_iff.mp (hinter ⟨ha.1, hb.1⟩))).elim
  | @cons x y z hxy w' ih =>
    by_cases hyv : y = v
    · exact List.mem_cons_of_mem _ (hyv ▸ w'.start_mem_support)
    · rcases hxy with hxy1 | hxy2
      · exact List.mem_cons_of_mem _ (ih ⟨(h1 hxy1).2, hyv⟩ hb)
      · exact (ha.2 (Set.mem_singleton_iff.mp (hinter ⟨ha.1, (h2 hxy2).1⟩))).elim

/-- Helper: any cycle in `G1 ⊔ G2` with `S1 ∩ S2 ⊆ {v}` lies wholly in `G1` or wholly in `G2`. -/
lemma cycle_in_oneSum {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 ⊆ {v})
    {u : V} (p : (G1 ⊔ G2).Walk u u) (hp : p.IsCycle) :
    (∀ k < p.length, G1.Adj (p.getVert k) (p.getVert (k + 1))) ∨
    (∀ k < p.length, G2.Adj (p.getVert k) (p.getVert (k + 1))) := by
  by_contra h
  push Not at h
  obtain ⟨⟨k1, hk1, hnot1⟩, ⟨k2, hk2, hnot2⟩⟩ := h
  have he1 : G2.Adj (p.getVert k1) (p.getVert (k1 + 1)) :=
    (Walk.adj_getVert_succ p hk1).resolve_left hnot1
  have he2 : G1.Adj (p.getVert k2) (p.getVert (k2 + 1)) :=
    (Walk.adj_getVert_succ p hk2).resolve_right hnot2
  have hget_len : p.getVert p.length = p.getVert 0 := by simp
  have hex_S2 : ∃ i < p.length, p.getVert i ∈ S2 ∧ p.getVert i ≠ v := by
    by_cases hne : p.getVert k1 ≠ v
    · exact ⟨k1, hk1, (h2 he1).1, hne⟩
    · push Not at hne
      have hne' : p.getVert (k1 + 1) ≠ v := fun heq => G2.ne_of_adj he1 (hne.trans heq.symm)
      by_cases hlt : k1 + 1 < p.length
      · exact ⟨k1 + 1, hlt, (h2 he1).2, hne'⟩
      · have heqL : k1 + 1 = p.length := by omega
        exact ⟨0, by omega, by rw [← hget_len, ← heqL]; exact (h2 he1).2,
          by rw [← hget_len, ← heqL]; exact hne'⟩
  have hex_S1 : ∃ i < p.length, p.getVert i ∈ S1 ∧ p.getVert i ≠ v := by
    by_cases hne : p.getVert k2 ≠ v
    · exact ⟨k2, hk2, (h1 he2).1, hne⟩
    · push Not at hne
      have hne' : p.getVert (k2 + 1) ≠ v := fun heq => G1.ne_of_adj he2 (hne.trans heq.symm)
      by_cases hlt : k2 + 1 < p.length
      · exact ⟨k2 + 1, hlt, (h1 he2).2, hne'⟩
      · have heqL : k2 + 1 = p.length := by omega
        exact ⟨0, by omega, by rw [← hget_len, ← heqL]; exact (h1 he2).2,
          by rw [← hget_len, ← heqL]; exact hne'⟩
  obtain ⟨i1, hi1, hS1, hne1⟩ := hex_S1
  obtain ⟨i2, hi2, hS2, hne2⟩ := hex_S2
  have hi_ne : i1 ≠ i2 := fun h => by
    subst h; exact hne1 (Set.mem_singleton_iff.mp (hinter ⟨hS1, hS2⟩))
  have hex_ab : ∃ a b : ℕ, a < b ∧ b < p.length ∧
      (((p.getVert a ∈ S1 ∧ p.getVert a ≠ v) ∧ (p.getVert b ∈ S2 ∧ p.getVert b ≠ v)) ∨
       ((p.getVert a ∈ S2 ∧ p.getVert a ≠ v) ∧ (p.getVert b ∈ S1 ∧ p.getVert b ≠ v))) := by
    rcases Nat.lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact ⟨i1, i2, hlt, hi2, Or.inl ⟨⟨hS1, hne1⟩, ⟨hS2, hne2⟩⟩⟩
    · exact ⟨i2, i1, hgt, hi1, Or.inr ⟨⟨hS2, hne2⟩, ⟨hS1, hne1⟩⟩⟩
  obtain ⟨a, b, hab, hb, hpair⟩ := hex_ab
  obtain ⟨w1, hw1⟩ := walk_subwalk_indices p a b (le_of_lt hab) (le_of_lt hb)
  have hv1 : v ∈ w1.support := by
    rcases hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · exact walk_sup_inter_singleton_mem h1 h2 hinter ha' hb' w1
    · have := walk_sup_inter_singleton_mem h1 h2 hinter hb' ha' w1.reverse
      simpa [Walk.support_reverse] using this
  obtain ⟨t1, ht1a, ht1b, ht1v⟩ := hw1 v hv1
  have ht1_ne_a : t1 ≠ a := fun h => by
    subst h; rcases hpair with ⟨ha', _⟩ | ⟨ha', _⟩ <;> exact ha'.2 ht1v
  have ht1_ne_b : t1 ≠ b := fun h => by
    subst h; rcases hpair with ⟨_, hb'⟩ | ⟨_, hb'⟩ <;> exact hb'.2 ht1v
  obtain ⟨w2a, hw2a⟩ := walk_subwalk_indices p b p.length (le_of_lt hb) le_rfl
  obtain ⟨w2b, hw2b⟩ := walk_subwalk_indices p 0 a (Nat.zero_le _) (by omega)
  let w2 : (G1 ⊔ G2).Walk (p.getVert b) (p.getVert a) :=
    w2a.append (Walk.copy w2b hget_len.symm rfl)
  have hv2 : v ∈ w2.support := by
    rcases hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · have := walk_sup_inter_singleton_mem h1 h2 hinter ha' hb' w2.reverse
      simpa [Walk.support_reverse] using this
    · exact walk_sup_inter_singleton_mem h1 h2 hinter hb' ha' w2
  have hsup2 : w2.support ⊆ w2a.support ++ w2b.support := by
    intro x hx
    rw [Walk.support_append, List.mem_append] at hx
    rcases hx with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (by simpa [Walk.support_copy] using List.mem_of_mem_tail h')
  rcases List.mem_append.mp (hsup2 hv2) with hv2a | hv2b
  · obtain ⟨t2, ht2a, ht2b, ht2v⟩ := hw2a v hv2a
    by_cases ht2L : t2 = p.length
    · have h0v : p.getVert 0 = v := by rw [← hget_len, ← ht2L, ht2v]
      have heq := cycle_getVert_inj hp (by omega : 0 < p.length) (by omega) (h0v.trans ht1v.symm)
      omega
    · have heq := cycle_getVert_inj hp (by omega) (by omega) (ht1v.trans ht2v.symm)
      omega
  · obtain ⟨t2, ht2a, ht2b, ht2v⟩ := hw2b v hv2b
    have heq := cycle_getVert_inj hp (by omega) (by omega) (ht1v.trans ht2v.symm)
    omega

/-- Lift a walk in `G` whose every step lies in `H` to a walk in `H`. -/
lemma walk_lift_of_steps {V : Type*} {G H : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hsteps : ∀ k < p.length, H.Adj (p.getVert k) (p.getVert (k + 1))) :
    ∃ q : H.Walk u v, q.length = p.length ∧ ∀ k, q.getVert k = p.getVert k := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl, fun _ => rfl⟩
  | @cons a b c hab p' ih =>
    have hab' : H.Adj a b := by simpa using hsteps 0 (by simp)
    have hsteps' : ∀ k < p'.length, H.Adj (p'.getVert k) (p'.getVert (k + 1)) := fun k hk => by
      simpa using hsteps (k + 1) (by simp; omega)
    obtain ⟨q', hlen', hget'⟩ := ih hsteps'
    refine ⟨Walk.cons hab' q', by simp [hlen'], ?_⟩
    intro k
    cases k with
    | zero => rfl
    | succ m => simpa using hget' m

/-- Helper: if a cycle `p` in `G` lifts to `q` in `H ≤ G`, then `q` is also a cycle. -/
lemma cycle_lift_isCycle {V : Type*} {G H : SimpleGraph V} (hle : H ≤ G) {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) {q : H.Walk u u}
    (hqlen : q.length = p.length) (hqget : ∀ k, q.getVert k = p.getVert k) :
    q.IsCycle := by
  have hmap : q.mapLe hle = p := by
    apply Walk.ext_support
    apply List.ext_getElem (by simp [hqlen])
    intro k _ hk2
    rw [Walk.length_support] at hk2
    have hA := Walk.getVert_eq_support_getElem (q.mapLe hle) (by simpa [hqlen] using Nat.lt_succ_iff.mp hk2)
    have hB := Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp hk2)
    rw [← hA, ← hB, Walk.getVert_map]
    exact hqget k
  exact Walk.IsCycle.of_mapLe (h := hle) (hmap ▸ hp)

/-- 1-Sum Theorem: Gluing two COGs supported on `S1, S2` with `S1 ∩ S2 ⊆ {v}` yields a COG! -/
theorem IsCOG.oneSum {V : Type*} [Fintype V] {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {v : V}
    (hG1 : IsCOG G1) (hG2 : IsCOG G2)
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 ⊆ {v}) :
    IsCOG (G1 ⊔ G2) := by
  classical
  constructor
  · rw [isOuterplanar_iff_emb_nat]
    obtain ⟨π1, hπ1_nc, hπ1_v⟩ := nonCrossing_emb_shift_zero hG1.1 v
    obtain ⟨π2, hπ2_nc, hπ2_v⟩ := nonCrossing_emb_shift_zero hG2.1 v
    obtain ⟨M1, hM1_pos, hM1⟩ := emb_nat_bdd π1
    obtain ⟨M2, hM2_pos, hM2⟩ := emb_nat_bdd π2
    let σFun : V → ℕ := fun x =>
      if x = v then 0
      else if x ∈ S1 then π1 x
      else if x ∈ S2 then M1 + π2 x
      else M1 + M2 + π1 x
    have hne1 : ∀ z, z ≠ v → 0 < π1 z := fun z hzv => by
      have : π1 z ≠ 0 := fun h0 => hzv (π1.injective (h0.trans hπ1_v.symm)); omega
    have hne2 : ∀ z, z ≠ v → 0 < π2 z := fun z hzv => by
      have : π2 z ≠ 0 := fun h0 => hzv (π2.injective (h0.trans hπ2_v.symm)); omega
    have hσ_inj : Function.Injective σFun := by
      intro x y hxy
      have hx1 := hM1 x; have hy1 := hM1 y
      have hx2 := hM2 x; have hy2 := hM2 y
      dsimp only [σFun] at hxy
      split_ifs at hxy with hx0 hy0 hxS1 hyS1 hxS2 hyS2
      all_goals
        first
        | exact hx0.trans hy0.symm
        | (have := hne1 x hx0; omega)
        | (have := hne1 y hy0; omega)
        | (have := hne2 x hx0; omega)
        | exact π1.injective (by omega)
        | exact π2.injective (by omega)
    refine ⟨⟨σFun, hσ_inj⟩, ?_⟩
    have hσ_S1 : ∀ x ∈ S1, σFun x = π1 x := fun x hx => by
      by_cases hxv : x = v <;> simp [σFun, hxv, hx, hπ1_v]
    have hσ_S2_val : ∀ x ∈ S2, σFun x = if x = v then 0 else M1 + π2 x := fun x hx => by
      by_cases hxv : x = v
      · simp [σFun, hxv]
      · have hxnot1 : x ∉ S1 := fun hx1 => hxv (Set.mem_singleton_iff.mp (hinter ⟨hx1, hx⟩))
        simp [σFun, hxv, hxnot1, hx]
    have hord2 : ∀ x ∈ S2, ∀ y ∈ S2, σFun x < σFun y ↔ π2 x < π2 y := by
      intro x hx y hy
      rw [hσ_S2_val x hx, hσ_S2_val y hy]
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · simp [hxv, hyv]
      · simp [hxv, hyv, hπ2_v, hne2 y hyv]
      · simp [hxv, hyv, hπ2_v]
      · simp [hxv, hyv]
    intro a b c d hab hcd hcr
    change Crosses (σFun a) (σFun b) (σFun c) (σFun d) at hcr
    rcases hab with hab1 | hab2 <;> rcases hcd with hcd1 | hcd2
    · rw [hσ_S1 a (h1 hab1).1, hσ_S1 b (h1 hab1).2,
          hσ_S1 c (h1 hcd1).1, hσ_S1 d (h1 hcd1).2] at hcr
      exact hπ1_nc hab1 hcd1 hcr
    · have ha1 : σFun a ≤ M1 := by rw [hσ_S1 a (h1 hab1).1]; exact le_of_lt (hM1 a)
      have hb1 : σFun b ≤ M1 := by rw [hσ_S1 b (h1 hab1).2]; exact le_of_lt (hM1 b)
      have hc2 : σFun c = 0 ∨ M1 ≤ σFun c := by
        rw [hσ_S2_val c (h2 hcd2).1]; split_ifs <;> omega
      have hd2 : σFun d = 0 ∨ M1 ≤ σFun d := by
        rw [hσ_S2_val d (h2 hcd2).2]; split_ifs <;> omega
      exact not_crosses_zero_split hc2 hd2 ha1 hb1 ((crosses_comm ..).mp hcr)
    · have hc1 : σFun c ≤ M1 := by rw [hσ_S1 c (h1 hcd1).1]; exact le_of_lt (hM1 c)
      have hd1 : σFun d ≤ M1 := by rw [hσ_S1 d (h1 hcd1).2]; exact le_of_lt (hM1 d)
      have ha2 : σFun a = 0 ∨ M1 ≤ σFun a := by
        rw [hσ_S2_val a (h2 hab2).1]; split_ifs <;> omega
      have hb2 : σFun b = 0 ∨ M1 ≤ σFun b := by
        rw [hσ_S2_val b (h2 hab2).2]; split_ifs <;> omega
      exact not_crosses_zero_split ha2 hb2 hc1 hd1 hcr
    · exact hπ2_nc hab2 hcd2
        ((crosses_iff_order_equiv hord2 (h2 hab2).1 (h2 hab2).2 (h2 hcd2).1 (h2 hcd2).2).mp hcr)
  · intro u p hp hlen
    rcases cycle_in_oneSum h1 h2 hinter p hp with hsteps1 | hsteps2
    · obtain ⟨q, hqlen, hqget⟩ := walk_lift_of_steps p hsteps1
      have hq_cyc := cycle_lift_isCycle le_sup_left hp hqlen hqget
      obtain ⟨i, j, hij, hnot, hadj⟩ := hG1.2 q hq_cyc (hqlen ▸ hlen)
      exact ⟨⟨i.val, hqlen ▸ i.isLt⟩, ⟨j.val, hqlen ▸ j.isLt⟩, hij,
        by simpa [hqlen] using hnot, Or.inl (by rwa [hqget i.val, hqget j.val] at hadj)⟩
    · obtain ⟨q, hqlen, hqget⟩ := walk_lift_of_steps p hsteps2
      have hq_cyc := cycle_lift_isCycle le_sup_right hp hqlen hqget
      obtain ⟨i, j, hij, hnot, hadj⟩ := hG2.2 q hq_cyc (hqlen ▸ hlen)
      exact ⟨⟨i.val, hqlen ▸ i.isLt⟩, ⟨j.val, hqlen ▸ j.isLt⟩, hij,
        by simpa [hqlen] using hnot, Or.inr (by rwa [hqget i.val, hqget j.val] at hadj)⟩

/-- Disjoint union of two COGs is a COG (special case of 1-sum). -/
theorem IsCOG.sup_disjoint {V : Type*} [Fintype V] {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (hG1 : IsCOG G1) (hG2 : IsCOG G2)
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hdisj : Disjoint S1 S2) :
    IsCOG (G1 ⊔ G2) := by
  by_cases hne : Nonempty V
  · obtain ⟨v⟩ := hne
    exact hG1.oneSum (v := v) hG2 h1 h2
      (by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj]; exact Set.empty_subset {v})
  · have : IsEmpty V := not_nonempty_iff.mp hne
    refine ⟨⟨Fintype.equivFin V, fun u => IsEmpty.elim this u⟩, fun u => IsEmpty.elim this u⟩

/-- Helper: in a 2-sum along edge `uv` (`S1 ∩ S2 ⊆ {u, v}`), any walk from `S1 \ {u, v}` to
`S2 \ {u, v}` must hit `u` or `v`. -/
lemma walk_sup_inter_pair_mem {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 ⊆ {u, v})
    {a b : V} (ha : a ∈ S1 ∧ a ≠ u ∧ a ≠ v) (hb : b ∈ S2 ∧ b ≠ u ∧ b ≠ v)
    (w : (G1 ⊔ G2).Walk a b) :
    u ∈ w.support ∨ v ∈ w.support := by
  induction w with
  | nil =>
    have hmem := hinter ⟨ha.1, hb.1⟩
    rcases hmem with rfl | rfl
    · exact (ha.2.1 rfl).elim
    · exact (ha.2.2 rfl).elim
  | @cons x y z hxy w' ih =>
    by_cases hyu : y = u
    · exact Or.inl (List.mem_cons_of_mem _ (hyu ▸ w'.start_mem_support))
    · by_cases hyv : y = v
      · exact Or.inr (List.mem_cons_of_mem _ (hyv ▸ w'.start_mem_support))
      · rcases hxy with hxy1 | hxy2
        · rcases ih ⟨(h1 hxy1).2, hyu, hyv⟩ hb with hu | hv
          · exact Or.inl (List.mem_cons_of_mem _ hu)
          · exact Or.inr (List.mem_cons_of_mem _ hv)
        · have hmem := hinter ⟨ha.1, (h2 hxy2).1⟩
          rcases hmem with rfl | rfl
          · exact (ha.2.1 rfl).elim
          · exact (ha.2.2 rfl).elim

/-- Side-to-Side 2-Sum Theorem: Gluing two COGs along a shared edge `uv` that is a side in BOTH
yields a COG! -/
theorem IsCOG.twoSum_side {V : Type*} [Fintype V] {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (hG1 : IsCOG G1) (hG2 : IsCOG G2)
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 ⊆ {u, v})
    (hs1 : IsSide G1 u v) (hs2 : IsSide G2 u v) :
    IsCOG (G1 ⊔ G2) := by
  classical
  have hne_uv : u ≠ v := G1.ne_of_adj hs1.1
  constructor
  · rw [isOuterplanar_iff_emb_nat]
    obtain ⟨π1, hπ1_nc, hπ1_u, hπ1_v⟩ := hG1.side_has_adjacent_order hs1
    obtain ⟨π2, hπ2_nc, hπ2_u, hπ2_v⟩ := hG2.side_has_adjacent_order hs2
    obtain ⟨M1, hM1_pos, hM1⟩ := emb_nat_bdd π1
    obtain ⟨M2, hM2_pos, hM2⟩ := emb_nat_bdd π2
    have hM2_ge2 : 2 ≤ M2 := by have := hM2 v; omega
    let σFun : V → ℕ := fun x =>
      if x = u then 0
      else if x = v then M2
      else if x ∈ S2 then M2 - π2 x
      else if x ∈ S1 then M2 + π1 x
      else M2 + M1 + π1 x
    have hπ1_ge2 : ∀ z, z ≠ u → z ≠ v → 2 ≤ π1 z := fun z hzu hzv => by
      have h0 : π1 z ≠ 0 := fun h => hzu (π1.injective (h.trans hπ1_u.symm))
      have h1' : π1 z ≠ 1 := fun h => hzv (π1.injective (h.trans hπ1_v.symm))
      omega
    have hπ2_ge2 : ∀ z, z ≠ u → z ≠ v → 2 ≤ π2 z := fun z hzu hzv => by
      have h0 : π2 z ≠ 0 := fun h => hzu (π2.injective (h.trans hπ2_u.symm))
      have h1' : π2 z ≠ 1 := fun h => hzv (π2.injective (h.trans hπ2_v.symm))
      omega
    -- Range classification for `σFun`: 5 pairwise disjoint ranges!
    have hσ_range : ∀ x : V,
        (x = u ∧ σFun x = 0) ∨
        (x = v ∧ σFun x = M2) ∨
        (x ≠ u ∧ x ≠ v ∧ x ∈ S2 ∧ σFun x = M2 - π2 x ∧ 1 ≤ σFun x ∧ σFun x < M2) ∨
        (x ≠ u ∧ x ≠ v ∧ x ∉ S2 ∧ x ∈ S1 ∧ σFun x = M2 + π1 x ∧ M2 < σFun x ∧ σFun x < M2 + M1) ∨
        (x ≠ u ∧ x ≠ v ∧ x ∉ S2 ∧ x ∉ S1 ∧ σFun x = M2 + M1 + π1 x ∧ M2 + M1 < σFun x) := by
      intro x
      by_cases hxu : x = u
      · exact Or.inl ⟨hxu, by simp [σFun, hxu]⟩
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl ⟨hxv, by simp [σFun, hxv, hne_uv.symm]⟩)
        · have hx1 := hπ1_ge2 x hxu hxv; have hx2 := hπ2_ge2 x hxu hxv
          have hxM1 := hM1 x; have hxM2 := hM2 x
          by_cases hxS2 : x ∈ S2
          · refine Or.inr (Or.inr (Or.inl ⟨hxu, hxv, hxS2, by simp [σFun, hxu, hxv, hxS2], ?_, ?_⟩))
            · simp [σFun, hxu, hxv, hxS2]; omega
            · simp [σFun, hxu, hxv, hxS2]; omega
          · by_cases hxS1 : x ∈ S1
            · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hxu, hxv, hxS2, hxS1, by simp [σFun, hxu, hxv, hxS2, hxS1], ?_, ?_⟩)))
              · simp [σFun, hxu, hxv, hxS2, hxS1]; omega
              · simp [σFun, hxu, hxv, hxS2, hxS1]; omega
            · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hxu, hxv, hxS2, hxS1, by simp [σFun, hxu, hxv, hxS2, hxS1], ?_⟩)))
              simp [σFun, hxu, hxv, hxS2, hxS1]; omega
    have hσ_inj : Function.Injective σFun := by
      intro x y hxy
      rcases hσ_range x with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨_, _, _, hx, hx1, hx2⟩ | ⟨_, _, _, _, hx, hx1, hx2⟩ | ⟨_, _, _, _, hx, hx1⟩ <;>
      rcases hσ_range y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨_, _, _, hy, hy1, hy2⟩ | ⟨_, _, _, _, hy, hy1, hy2⟩ | ⟨_, _, _, _, hy, hy1⟩
      all_goals
        first
        | rfl
        | (have := hM2 x; have := hM2 y; exact π2.injective (by omega))
        | exact π1.injective (by omega)
    refine ⟨⟨σFun, hσ_inj⟩, ?_⟩
    have hσ_S1_val : ∀ x ∈ S1, σFun x = if x = u then 0 else if x = v then M2 else M2 + π1 x := by
      intro x hx
      by_cases hxu : x = u
      · simp [σFun, hxu]
      · by_cases hxv : x = v
        · simp [σFun, hxv, hne_uv.symm]
        · have hxnot2 : x ∉ S2 := fun hx2 => by
            rcases hinter ⟨hx, hx2⟩ with rfl | rfl
            · exact hxu rfl
            · exact hxv rfl
          simp [σFun, hxu, hxv, hxnot2, hx]
    have hσ_S2_val : ∀ x ∈ S2, σFun x = if x = u then 0 else if x = v then M2 else M2 - π2 x := by
      intro x hx
      by_cases hxu : x = u
      · simp [σFun, hxu]
      · by_cases hxv : x = v
        · simp [σFun, hxv, hne_uv.symm]
        · simp [σFun, hxu, hxv, hx]
    have hord1 : ∀ x ∈ S1, ∀ y ∈ S1, σFun x < σFun y ↔ π1 x < π1 y := by
      intro x hx y hy
      rw [hσ_S1_val x hx, hσ_S1_val y hy]
      by_cases hxu : x = u
      · by_cases hyu : y = u
        · simp [hxu, hyu]
        · by_cases hyv : y = v
          · simp [hxu, hyv, hne_uv.symm, hπ1_u, hπ1_v, hM2_pos]
          · have := hπ1_ge2 y hyu hyv
            simp [hxu, hyu, hyv, hπ1_u]; omega
      · by_cases hxv : x = v
        · by_cases hyu : y = u
          · simp [hxv, hyu, hne_uv.symm, hπ1_u, hπ1_v]
          · by_cases hyv : y = v
            · simp [hxv, hyv, hne_uv.symm]
            · have := hπ1_ge2 y hyu hyv
              simp [hxv, hyu, hyv, hne_uv.symm, hπ1_v]; omega
        · have := hπ1_ge2 x hxu hxv
          by_cases hyu : y = u
          · simp [hxu, hxv, hyu, hπ1_u]
          · by_cases hyv : y = v
            · simp [hxu, hxv, hyv, hne_uv.symm, hπ1_v]; omega
            · simp [hxu, hxv, hyu, hyv]
    have hnc_S2 : ∀ a b c d : V, a ∈ S2 → b ∈ S2 → c ∈ S2 → d ∈ S2 →
        Crosses (σFun a) (σFun b) (σFun c) (σFun d) → Crosses (π2 a) (π2 b) (π2 c) (π2 d) := by
      intro a b c d ha hb hc hd hcr
      let rf : V → ℕ := fun x => if π2 x = 0 then 0 else (M2 + 1) - π2 x
      have hrf_u : rf u = 0 := by simp [rf, hπ2_u]
      have hrf_v : rf v = M2 := by simp [rf, hπ2_v]
      have hrf_other : ∀ x, x ≠ u → x ≠ v → rf x = M2 + 1 - π2 x := fun x hxu hxv => by
        have := hπ2_ge2 x hxu hxv
        simp [rf, show π2 x ≠ 0 by omega]
      have hord2 : ∀ x ∈ S2, ∀ y ∈ S2, σFun x < σFun y ↔ rf x < rf y := by
        intro x hx y hy
        rw [hσ_S2_val x hx, hσ_S2_val y hy]
        have hxM := hM2 x; have hyM := hM2 y
        by_cases hxu : x = u
        · by_cases hyu : y = u
          · simp [hxu, hyu]
          · by_cases hyv : y = v
            · simp [hxu, hyv, hne_uv.symm, hrf_u, hrf_v]
            · have := hπ2_ge2 y hyu hyv
              simp [hxu, hyu, hyv, hrf_u, hrf_other y hyu hyv]; omega
        · by_cases hxv : x = v
          · by_cases hyu : y = u
            · simp [hxv, hyu, hne_uv.symm, hrf_u, hrf_v]
            · by_cases hyv : y = v
              · simp [hxv, hyv, hne_uv.symm]
              · have := hπ2_ge2 y hyu hyv
                simp [hxv, hyu, hyv, hne_uv.symm, hrf_v, hrf_other y hyu hyv]; omega
          · have := hπ2_ge2 x hxu hxv
            by_cases hyu : y = u
            · simp [hxu, hxv, hyu, hrf_u, hrf_other x hxu hxv]
            · by_cases hyv : y = v
              · simp [hxu, hxv, hyv, hne_uv.symm, hrf_v, hrf_other x hxu hxv]; omega
              · have := hπ2_ge2 y hyu hyv
                simp [hxu, hxv, hyu, hyv, hrf_other x hxu hxv, hrf_other y hyu hyv]; omega
      have hcr_rf := (crosses_iff_order_equiv hord2 ha hb hc hd).mp hcr
      exact (crosses_refl_fix_zero (B := M2 + 1) (by have := hM2 a; omega)
        (by have := hM2 b; omega) (by have := hM2 c; omega) (by have := hM2 d; omega)).mp hcr_rf
    intro a b c d hab hcd hcr
    change Crosses (σFun a) (σFun b) (σFun c) (σFun d) at hcr
    rcases hab with hab1 | hab2 <;> rcases hcd with hcd1 | hcd2
    · exact hπ1_nc hab1 hcd1
        ((crosses_iff_order_equiv hord1 (h1 hab1).1 (h1 hab1).2 (h1 hcd1).1 (h1 hcd1).2).mp hcr)
    · have ha1 : σFun a = 0 ∨ M2 ≤ σFun a := by
        rw [hσ_S1_val a (h1 hab1).1]; split_ifs <;> omega
      have hb1 : σFun b = 0 ∨ M2 ≤ σFun b := by
        rw [hσ_S1_val b (h1 hab1).2]; split_ifs <;> omega
      have hc2 : σFun c ≤ M2 := by rw [hσ_S2_val c (h2 hcd2).1]; split_ifs <;> omega
      have hd2 : σFun d ≤ M2 := by rw [hσ_S2_val d (h2 hcd2).2]; split_ifs <;> omega
      exact not_crosses_zero_split ha1 hb1 hc2 hd2 hcr
    · have hc1 : σFun c = 0 ∨ M2 ≤ σFun c := by
        rw [hσ_S1_val c (h1 hcd1).1]; split_ifs <;> omega
      have hd1 : σFun d = 0 ∨ M2 ≤ σFun d := by
        rw [hσ_S1_val d (h1 hcd1).2]; split_ifs <;> omega
      have ha2 : σFun a ≤ M2 := by rw [hσ_S2_val a (h2 hab2).1]; split_ifs <;> omega
      have hb2 : σFun b ≤ M2 := by rw [hσ_S2_val b (h2 hab2).2]; split_ifs <;> omega
      exact not_crosses_zero_split hc1 hd1 ha2 hb2 ((crosses_comm ..).mp hcr)
    · exact hπ2_nc hab2 hcd2 (hnc_S2 a b c d (h2 hab2).1 (h2 hab2).2 (h2 hcd2).1 (h2 hcd2).2 hcr)
  · intro w0 p hp hlen
    by_cases hall1 : ∀ k < p.length, G1.Adj (p.getVert k) (p.getVert (k + 1))
    · obtain ⟨q, hqlen, hqget⟩ := walk_lift_of_steps p hall1
      have hq_cyc := cycle_lift_isCycle le_sup_left hp hqlen hqget
      obtain ⟨i, j, hij, hnot, hadj⟩ := hG1.2 q hq_cyc (hqlen ▸ hlen)
      exact ⟨⟨i.val, hqlen ▸ i.isLt⟩, ⟨j.val, hqlen ▸ j.isLt⟩, hij,
        by simpa [hqlen] using hnot, Or.inl (by rwa [hqget i.val, hqget j.val] at hadj)⟩
    · by_cases hall2 : ∀ k < p.length, G2.Adj (p.getVert k) (p.getVert (k + 1))
      · obtain ⟨q, hqlen, hqget⟩ := walk_lift_of_steps p hall2
        have hq_cyc := cycle_lift_isCycle le_sup_right hp hqlen hqget
        obtain ⟨i, j, hij, hnot, hadj⟩ := hG2.2 q hq_cyc (hqlen ▸ hlen)
        exact ⟨⟨i.val, hqlen ▸ i.isLt⟩, ⟨j.val, hqlen ▸ j.isLt⟩, hij,
          by simpa [hqlen] using hnot, Or.inr (by rwa [hqget i.val, hqget j.val] at hadj)⟩
      · push Not at hall1 hall2
        obtain ⟨k1, hk1, hnot1⟩ := hall1
        obtain ⟨k2, hk2, hnot2⟩ := hall2
        have he1 : G2.Adj (p.getVert k1) (p.getVert (k1 + 1)) :=
          (Walk.adj_getVert_succ p hk1).resolve_left hnot1
        have he2 : G1.Adj (p.getVert k2) (p.getVert (k2 + 1)) :=
          (Walk.adj_getVert_succ p hk2).resolve_right hnot2
        have hget_len : p.getVert p.length = p.getVert 0 := by simp
        have hex_S2 : ∃ i < p.length, p.getVert i ∈ S2 ∧ p.getVert i ≠ u ∧ p.getVert i ≠ v := by
          by_cases h1' : p.getVert k1 ≠ u ∧ p.getVert k1 ≠ v
          · exact ⟨k1, hk1, (h2 he1).1, h1'.1, h1'.2⟩
          · have h2' : p.getVert (k1 + 1) ≠ u ∧ p.getVert (k1 + 1) ≠ v := by
              constructor
              · intro heq
                rcases not_and_or.mp h1' with h | h <;> push Not at h
                · exact G2.ne_of_adj he1 (h.trans heq.symm)
                · exact hnot1 (h.symm ▸ heq.symm ▸ hs1.1.symm)
              · intro heq
                rcases not_and_or.mp h1' with h | h <;> push Not at h
                · exact hnot1 (h.symm ▸ heq.symm ▸ hs1.1)
                · exact G2.ne_of_adj he1 (h.trans heq.symm)
            by_cases hlt : k1 + 1 < p.length
            · exact ⟨k1 + 1, hlt, (h2 he1).2, h2'.1, h2'.2⟩
            · have heqL : k1 + 1 = p.length := by omega
              exact ⟨0, by omega, by rw [← hget_len, ← heqL]; exact (h2 he1).2,
                by rw [← hget_len, ← heqL]; exact h2'.1, by rw [← hget_len, ← heqL]; exact h2'.2⟩
        have hex_S1 : ∃ i < p.length, p.getVert i ∈ S1 ∧ p.getVert i ≠ u ∧ p.getVert i ≠ v := by
          by_cases h1' : p.getVert k2 ≠ u ∧ p.getVert k2 ≠ v
          · exact ⟨k2, hk2, (h1 he2).1, h1'.1, h1'.2⟩
          · have h2' : p.getVert (k2 + 1) ≠ u ∧ p.getVert (k2 + 1) ≠ v := by
              constructor
              · intro heq
                rcases not_and_or.mp h1' with h | h <;> push Not at h
                · exact G1.ne_of_adj he2 (h.trans heq.symm)
                · exact hnot2 (h.symm ▸ heq.symm ▸ hs2.1.symm)
              · intro heq
                rcases not_and_or.mp h1' with h | h <;> push Not at h
                · exact hnot2 (h.symm ▸ heq.symm ▸ hs2.1)
                · exact G1.ne_of_adj he2 (h.trans heq.symm)
            by_cases hlt : k2 + 1 < p.length
            · exact ⟨k2 + 1, hlt, (h1 he2).2, h2'.1, h2'.2⟩
            · have heqL : k2 + 1 = p.length := by omega
              exact ⟨0, by omega, by rw [← hget_len, ← heqL]; exact (h1 he2).2,
                by rw [← hget_len, ← heqL]; exact h2'.1, by rw [← hget_len, ← heqL]; exact h2'.2⟩
        obtain ⟨i1, hi1, hS1, hne1u, hne1v⟩ := hex_S1
        obtain ⟨i2, hi2, hS2, hne2u, hne2v⟩ := hex_S2
        have hi_ne : i1 ≠ i2 := fun h => by
          subst h
          rcases hinter ⟨hS1, hS2⟩ with h' | h'
          · exact hne1u h'
          · exact hne1v h'
        have hpair_ordered :
            ∃ a b : ℕ, a < b ∧ b < p.length ∧
            (((p.getVert a ∈ S1 ∧ p.getVert a ≠ u ∧ p.getVert a ≠ v) ∧
              (p.getVert b ∈ S2 ∧ p.getVert b ≠ u ∧ p.getVert b ≠ v)) ∨
             ((p.getVert a ∈ S2 ∧ p.getVert a ≠ u ∧ p.getVert a ≠ v) ∧
              (p.getVert b ∈ S1 ∧ p.getVert b ≠ u ∧ p.getVert b ≠ v))) := by
          rcases Nat.lt_or_gt_of_ne hi_ne with hlt | hgt
          · exact ⟨i1, i2, hlt, hi2, Or.inl ⟨⟨hS1, hne1u, hne1v⟩, ⟨hS2, hne2u, hne2v⟩⟩⟩
          · exact ⟨i2, i1, hgt, hi1, Or.inr ⟨⟨hS2, hne2u, hne2v⟩, ⟨hS1, hne1u, hne1v⟩⟩⟩
        obtain ⟨a, b, hab, hb, hpair⟩ := hpair_ordered
        have ha_ne : p.getVert a ≠ u ∧ p.getVert a ≠ v := by
          rcases hpair with ⟨ha', _⟩ | ⟨ha', _⟩ <;> exact ha'.2
        have hb_ne : p.getVert b ≠ u ∧ p.getVert b ≠ v := by
          rcases hpair with ⟨_, hb'⟩ | ⟨_, hb'⟩ <;> exact hb'.2
        obtain ⟨w1, hw1⟩ := walk_subwalk_indices p a b (le_of_lt hab) (le_of_lt hb)
        have hhit1 : u ∈ w1.support ∨ v ∈ w1.support := by
          rcases hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · exact walk_sup_inter_pair_mem h1 h2 hinter ha' hb' w1
          · have := walk_sup_inter_pair_mem h1 h2 hinter hb' ha' w1.reverse
            simpa [Walk.support_reverse] using this
        have ht1_ex : ∃ t1, a < t1 ∧ t1 < b ∧ (p.getVert t1 = u ∨ p.getVert t1 = v) := by
          rcases hhit1 with hu | hv
          · obtain ⟨t, ht1, ht2, htu⟩ := hw1 u hu
            have hta : t ≠ a := fun h => ha_ne.1 (h ▸ htu)
            have htb : t ≠ b := fun h => hb_ne.1 (h ▸ htu)
            exact ⟨t, by omega, by omega, Or.inl htu⟩
          · obtain ⟨t, ht1, ht2, htv⟩ := hw1 v hv
            have hta : t ≠ a := fun h => ha_ne.2 (h ▸ htv)
            have htb : t ≠ b := fun h => hb_ne.2 (h ▸ htv)
            exact ⟨t, by omega, by omega, Or.inr htv⟩
        obtain ⟨w2a, hw2a⟩ := walk_subwalk_indices p b p.length (le_of_lt hb) le_rfl
        obtain ⟨w2b, hw2b⟩ := walk_subwalk_indices p 0 a (Nat.zero_le _) (by omega)
        let w2 : (G1 ⊔ G2).Walk (p.getVert b) (p.getVert a) :=
          w2a.append (Walk.copy w2b hget_len.symm rfl)
        have hhit2 : u ∈ w2.support ∨ v ∈ w2.support := by
          rcases hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · have := walk_sup_inter_pair_mem h1 h2 hinter ha' hb' w2.reverse
            simpa [Walk.support_reverse] using this
          · exact walk_sup_inter_pair_mem h1 h2 hinter hb' ha' w2
        have hsup2 : w2.support ⊆ w2a.support ++ w2b.support := by
          intro x hx
          rw [Walk.support_append, List.mem_append] at hx
          rcases hx with h' | h'
          · exact List.mem_append_left _ h'
          · exact List.mem_append_right _ (by simpa [Walk.support_copy] using List.mem_of_mem_tail h')
        have extract : ∀ z, (p.getVert a ≠ z ∧ p.getVert b ≠ z) → z ∈ w2.support →
            ∃ t2, t2 < p.length ∧ (b < t2 ∨ t2 < a) ∧ p.getVert t2 = z := by
          intro z ⟨haz, hbz⟩ hzm
          rcases List.mem_append.mp (hsup2 hzm) with hza | hzb
          · obtain ⟨t, ht1, ht2, htz⟩ := hw2a z hza
            have htb : t ≠ b := fun h => hbz (h ▸ htz)
            by_cases htL : t = p.length
            · have h0z : p.getVert 0 = z := by rw [← hget_len, ← htL, htz]
              have ha0 : a ≠ 0 := fun h => haz (h ▸ h0z)
              exact ⟨0, by omega, Or.inr (by omega), h0z⟩
            · exact ⟨t, by omega, Or.inl (by omega), htz⟩
          · obtain ⟨t, ht1, ht2, htz⟩ := hw2b z hzb
            have hta : t ≠ a := fun h => haz (h ▸ htz)
            exact ⟨t, by omega, Or.inr (by omega), htz⟩
        have ht2_ex : ∃ t2, t2 < p.length ∧ (b < t2 ∨ t2 < a) ∧ (p.getVert t2 = u ∨ p.getVert t2 = v) := by
          rcases hhit2 with hu | hv
          · obtain ⟨t2, ht2l, ht2r, ht2u⟩ := extract u ⟨ha_ne.1, hb_ne.1⟩ hu
            exact ⟨t2, ht2l, ht2r, Or.inl ht2u⟩
          · obtain ⟨t2, ht2l, ht2r, ht2v⟩ := extract v ⟨ha_ne.2, hb_ne.2⟩ hv
            exact ⟨t2, ht2l, ht2r, Or.inr ht2v⟩
        obtain ⟨t1, ht1a, ht1b, ht1⟩ := ht1_ex
        obtain ⟨t2, ht2l, ht2r, ht2⟩ := ht2_ex
        have ht12_ne : t1 ≠ t2 := by omega
        have hverts_ne : p.getVert t1 ≠ p.getVert t2 := fun h =>
          ht12_ne (cycle_getVert_inj hp (by omega) ht2l h)
        have hadj_t : (G1 ⊔ G2).Adj (p.getVert t1) (p.getVert t2) := by
          rcases ht1 with h1' | h1' <;> rcases ht2 with h2' | h2'
          · exact (hverts_ne (h1'.trans h2'.symm)).elim
          · exact Or.inl (h1'.symm ▸ h2'.symm ▸ hs1.1)
          · exact Or.inl (h1'.symm ▸ h2'.symm ▸ hs1.1.symm)
          · exact (hverts_ne (h1'.trans h2'.symm)).elim
        rcases ht2r with ht2b | ht2a
        · exact ⟨⟨t1, by omega⟩, ⟨t2, ht2l⟩, by show t1 + 1 < t2; omega,
            by show ¬(t1 = 0 ∧ t2 + 1 = p.length); omega, hadj_t⟩
        · exact ⟨⟨t2, ht2l⟩, ⟨t1, by omega⟩, by show t2 + 1 < t1; omega,
            by show ¬(t2 = 0 ∧ t1 + 1 = p.length); omega, hadj_t.symm⟩

/-- Attaching a new triangle `(u, v, w)` along a side `uv` of a COG preserves `IsCOG`. -/
theorem IsCOG.attachTriangle_side {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Set V}
    {u v w : V} (hG : IsCOG G) (hsupp : SupportedOn G S) (hs : IsSide G u v) (hw : w ∉ S) :
    IsCOG (G ⊔ SimpleGraph.fromEdgeSet {s(u, v), s(u, w), s(v, w)}) := by
  let T : SimpleGraph V := SimpleGraph.fromEdgeSet {s(u, v), s(u, w), s(v, w)}
  have huS : u ∈ S := (hsupp hs.1).1
  have hvS : v ∈ S := (hsupp hs.1).2
  have hne_uv : u ≠ v := G.ne_of_adj hs.1
  have hT_supp : SupportedOn T {u, v, w} := by
    intro a b hab
    simp only [T, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hab
    rcases hab.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp
  have hT_cog : IsCOG T := by
    constructor
    · rw [isOuterplanar_iff_emb_nat]
      classical
      let σ : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
      refine ⟨σ, ?_⟩
      intro a b c d hab hcd hcr
      rcases hT_supp hab with ⟨ha, hb⟩
      rcases hT_supp hcd with ⟨hc, hd⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      (unfold Crosses at hcr; omega)
    · intro x p hp hlen
      exfalso
      have h4 : ∀ k < 4, p.getVert k ∈ ({u, v, w} : Set V) := fun k hk =>
        (hT_supp (Walk.adj_getVert_succ p (by omega))).1
      have hne : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → p.getVert i ≠ p.getVert j :=
        fun i j hi hj hij heq => hij (cycle_getVert_inj hp (by omega) (by omega) heq)
      have h0 := h4 0 (by omega); have h1 := h4 1 (by omega)
      have h2 := h4 2 (by omega); have h3 := h4 3 (by omega)
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
      all_goals
        first
        | exact hne 0 1 (by omega) (by omega) (by omega) (h0.trans h1.symm)
        | exact hne 0 2 (by omega) (by omega) (by omega) (h0.trans h2.symm)
        | exact hne 0 3 (by omega) (by omega) (by omega) (h0.trans h3.symm)
        | exact hne 1 2 (by omega) (by omega) (by omega) (h1.trans h2.symm)
        | exact hne 1 3 (by omega) (by omega) (by omega) (h1.trans h3.symm)
        | exact hne 2 3 (by omega) (by omega) (by omega) (h2.trans h3.symm)
  have hT_side : IsSide T u v := by
    refine ⟨?_, ?_⟩
    · simp [T, fromEdgeSet_adj, hne_uv]
    · intro x₁ x₂ hu1 hv1 hu2 hv2
      have h1' : x₁ = w := by
        rcases (hT_supp hu1).2 with rfl | rfl | rfl
        · exact (T.ne_of_adj hu1 rfl).elim
        · exact (T.ne_of_adj hv1 rfl).elim
        · rfl
      have h2' : x₂ = w := by
        rcases (hT_supp hu2).2 with rfl | rfl | rfl
        · exact (T.ne_of_adj hu2 rfl).elim
        · exact (T.ne_of_adj hv2 rfl).elim
        · rfl
      exact h1'.trans h2'.symm
  have hinter : S ∩ {u, v, w} ⊆ {u, v} := by
    intro x ⟨hxS, hxT⟩
    rcases hxT with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hw hxS).elim
  exact hG.twoSum_side hT_cog hsupp hT_supp hinter hs hT_side

/-- Restrict a graph `G` to the edges with both endpoints in `C`. -/
def restrictSet {V : Type*} (G : SimpleGraph V) (C : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ C ∧ v ∈ C
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _u h => G.ne_of_adj h.1 rfl⟩

lemma restrictSet_supportedOn {V : Type*} (G : SimpleGraph V) (C : Set V) :
    SupportedOn (restrictSet G C) C :=
  fun _ _ h => h.2

lemma IsCOG.restrictSet_isCOG {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsCOG G) (C : Set V) :
    IsCOG (restrictSet G C) := by
  have hle : restrictSet G C ≤ G := fun _ _ h => h.1
  refine ⟨hG.1.mono hle, ?_⟩
  intro u p hp hlen
  let q : G.Walk u u := p.mapLe hle
  have hq_cyc : q.IsCycle := hp.mapLe hle
  have hq_len : q.length = p.length := p.length_map _
  obtain ⟨i, j, hij, hnot, hadj⟩ := hG.2 q hq_cyc (hq_len ▸ hlen)
  have hgi : q.getVert i.val = p.getVert i.val := by simp [q, Walk.getVert_map]
  have hgj : q.getVert j.val = p.getVert j.val := by simp [q, Walk.getVert_map]
  rw [hgi, hgj] at hadj
  have hmem : ∀ k < p.length, p.getVert k ∈ C := fun k hk =>
    (Walk.adj_getVert_succ p hk).2.1
  exact ⟨⟨i.val, hq_len ▸ i.isLt⟩, ⟨j.val, hq_len ▸ j.isLt⟩, hij,
    by simpa [hq_len] using hnot, ⟨hadj, hmem i.val (hq_len ▸ i.isLt), hmem j.val (hq_len ▸ j.isLt)⟩⟩

/-- Master Bridge-Path Gluing Theorem:
Suppose `G1` (supported on `S1`) and `G2` (supported on `S2`) are COGs, and `F` is a set of edges
such that:
1. Every edge of `F` is already an edge of `G1`,
2. Every edge of `F` is a bridge of `G2`,
3. Every connected component of `G2.deleteEdges F` intersects `S1` in at most one vertex.
Then `G1 ⊔ G2` is a COG! -/
theorem IsCOG.glueAlongBridges {V : Type*} [Fintype V] {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (hG1 : IsCOG G1) (hG2 : IsCOG G2)
    (h1 : SupportedOn G1 S1) (_h2 : SupportedOn G2 S2)
    (F : Set (Sym2 V))
    (hF_in_G1 : ∀ u v, s(u, v) ∈ F → G2.Adj u v → G1.Adj u v)
    (hF_bridge : ∀ e ∈ F, G2.IsBridge e)
    (hsep : ∀ x ∈ S1, ∀ y ∈ S1, (G2.deleteEdges F).Reachable x y → x = y) :
    IsCOG (G1 ⊔ G2) := by
  classical
  let H : SimpleGraph V := G2.deleteEdges F
  have hH_cog : IsCOG H := hG2.deleteEdges_of_bridges F hF_bridge
  have hsup_eq : G1 ⊔ G2 = G1 ⊔ H := by
    ext u v
    simp only [sup_adj, H, deleteEdges_adj]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hF : s(u, v) ∈ F
        · exact Or.inl (hF_in_G1 u v hF h)
        · exact Or.inr ⟨h, hF⟩
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
  rw [hsup_eq]
  suffices key : ∀ (n : ℕ) (A : Finset V), A.card = n →
      (∀ x ∈ A, ∀ y, H.Adj x y → y ∈ A) →
      IsCOG (G1 ⊔ restrictSet H (A : Set V)) by
    have hfin : IsCOG (G1 ⊔ restrictSet H ((Finset.univ : Finset V) : Set V)) :=
      key (Fintype.card V) Finset.univ rfl (fun _ _ _ _ => Finset.mem_univ _)
    have hreq : restrictSet H ((Finset.univ : Finset V) : Set V) = H := by
      ext u v; simp [restrictSet]
    rwa [hreq] at hfin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hcard hclosed
    by_cases hA : A = ∅
    · subst hA
      have : restrictSet H (∅ : Set V) = ⊥ := by ext u v; simp [restrictSet]
      simpa [this] using hG1
    · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hA
      let C : Finset V := A.filter (fun x => SimpleGraph.Reachable H a x)
      let B : Finset V := A \ C
      have haC : a ∈ C := Finset.mem_filter.mpr ⟨ha, Reachable.refl a⟩
      have hB_lt : B.card < n := by
        have hsub : B ⊂ A := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
          have : a ∈ B := heq ▸ ha
          exact (Finset.mem_sdiff.mp this).2 haC
        rw [← hcard]
        exact Finset.card_lt_card hsub
      have hB_closed : ∀ x ∈ B, ∀ y, H.Adj x y → y ∈ B := by
        intro x hx y hxy
        rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxnotC⟩
        have hyA : y ∈ A := hclosed x hxA y hxy
        refine Finset.mem_sdiff.mpr ⟨hyA, fun hyC => hxnotC ?_⟩
        exact Finset.mem_filter.mpr ⟨hxA, (Finset.mem_filter.mp hyC).2.trans hxy.symm.reachable⟩
      have hsplit : restrictSet H (A : Set V) =
          restrictSet H (B : Set V) ⊔ restrictSet H (C : Set V) := by
        ext x y
        simp only [sup_adj, restrictSet, Finset.mem_coe, B, C, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨hxy, hxA, hyA⟩
          by_cases hrx : SimpleGraph.Reachable H a x
          · exact Or.inr ⟨hxy, ⟨hxA, hrx⟩, ⟨hyA, hrx.trans hxy.reachable⟩⟩
          · refine Or.inl ⟨hxy, ⟨hxA, fun h => hrx h.2⟩, ⟨hyA, fun h => hrx ?_⟩⟩
            exact h.2.trans hxy.symm.reachable
        · rintro (⟨hxy, ⟨hxA, _⟩, ⟨hyA, _⟩⟩ | ⟨hxy, ⟨hxA, _⟩, ⟨hyA, _⟩⟩) <;>
            exact ⟨hxy, hxA, hyA⟩
      rw [hsplit, ← sup_assoc]
      have hleft_cog : IsCOG (G1 ⊔ restrictSet H (B : Set V)) := ih B.card hB_lt B rfl hB_closed
      have hright_cog : IsCOG (restrictSet H (C : Set V)) := hH_cog.restrictSet_isCOG (C : Set V)
      have hleft_supp : SupportedOn (G1 ⊔ restrictSet H (B : Set V)) (S1 ∪ (B : Set V)) := by
        intro x y hxy
        rcases hxy with h | h
        · exact ⟨Or.inl (h1 h).1, Or.inl (h1 h).2⟩
        · exact ⟨Or.inr h.2.1, Or.inr h.2.2⟩
      have hright_supp : SupportedOn (restrictSet H (C : Set V)) (C : Set V) :=
        restrictSet_supportedOn H (C : Set V)
      have hinter_sub : ∀ x ∈ (S1 ∪ (B : Set V)) ∩ (C : Set V),
          ∀ y ∈ (S1 ∪ (B : Set V)) ∩ (C : Set V), x = y := by
        intro x ⟨hxLB, hxC⟩ y ⟨hyLB, hyC⟩
        have hxS1 : x ∈ S1 := by
          rcases hxLB with hx1 | hxB
          · exact hx1
          · exact ((Finset.mem_sdiff.mp hxB).2 hxC).elim
        have hyS1 : y ∈ S1 := by
          rcases hyLB with hy1 | hyB
          · exact hy1
          · exact ((Finset.mem_sdiff.mp hyB).2 hyC).elim
        have hrx : SimpleGraph.Reachable H a x := (Finset.mem_filter.mp hxC).2
        have hry : SimpleGraph.Reachable H a y := (Finset.mem_filter.mp hyC).2
        exact hsep x hxS1 y hyS1 (hrx.symm.trans hry)
      by_cases hex : ∃ v, v ∈ (S1 ∪ (B : Set V)) ∩ (C : Set V)
      · obtain ⟨v, hv⟩ := hex
        exact hleft_cog.oneSum hright_cog hleft_supp hright_supp
          (fun x hx => Set.mem_singleton_iff.mpr (hinter_sub x hx v hv))
      · push Not at hex
        have hdisj : Disjoint (S1 ∪ (B : Set V)) (C : Set V) := by
          rw [Set.disjoint_iff_inter_eq_empty]
          ext x; simp only [Set.mem_empty_iff_false, iff_false]; exact hex x
        exact hleft_cog.sup_disjoint hright_cog hleft_supp hright_supp hdisj

/-- Common neighbors of edges in `G1` are preserved under `glueAlongBridges`. -/
lemma common_neighbor_glueAlongBridges_left {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (h1 : SupportedOn G1 S1) (_h2 : SupportedOn G2 S2)
    (F : Set (Sym2 V))
    (hF_in_G1 : ∀ u v, s(u, v) ∈ F → G2.Adj u v → G1.Adj u v)
    (hsep : ∀ x ∈ S1, ∀ y ∈ S1, (G2.deleteEdges F).Reachable x y → x = y)
    {u v w : V} (huv : G1.Adj u v)
    (huw : (G1 ⊔ G2).Adj u w) (hvw : (G1 ⊔ G2).Adj v w) :
    G1.Adj u w ∧ G1.Adj v w := by
  have huS : u ∈ S1 := (h1 huv).1
  have hvS : v ∈ S1 := (h1 huv).2
  have hne : u ≠ v := G1.ne_of_adj huv
  let H := G2.deleteEdges F
  have hto : ∀ a b, (G1 ⊔ G2).Adj a b → G1.Adj a b ∨ H.Adj a b := by
    intro a b hab
    rcases hab with h | h
    · exact Or.inl h
    · by_cases hF : s(a, b) ∈ F
      · exact Or.inl (hF_in_G1 a b hF h)
      · exact Or.inr (deleteEdges_adj.mpr ⟨h, hF⟩)
  rcases hto u w huw with hu1 | huH <;> rcases hto v w hvw with hv1 | hvH
  · exact ⟨hu1, hv1⟩
  · have heq := hsep v hvS w (h1 hu1).2 hvH.reachable
    exact (G2.ne_of_adj (deleteEdges_adj.mp hvH).1 heq).elim
  · have heq := hsep u huS w (h1 hv1).2 huH.reachable
    exact (G2.ne_of_adj (deleteEdges_adj.mp huH).1 heq).elim
  · exact (hne (hsep u huS v hvS (huH.reachable.trans hvH.symm.reachable))).elim

lemma IsSide.glueAlongBridges_left {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (F : Set (Sym2 V))
    (hF_in_G1 : ∀ u v, s(u, v) ∈ F → G2.Adj u v → G1.Adj u v)
    (hsep : ∀ x ∈ S1, ∀ y ∈ S1, (G2.deleteEdges F).Reachable x y → x = y)
    {u v : V} (hs : IsSide G1 u v) :
    IsSide (G1 ⊔ G2) u v := by
  refine ⟨Or.inl hs.1, ?_⟩
  intro w₁ w₂ hu1 hv1 hu2 hv2
  have hA := common_neighbor_glueAlongBridges_left h1 h2 F hF_in_G1 hsep hs.1 hu1 hv1
  have hB := common_neighbor_glueAlongBridges_left h1 h2 F hF_in_G1 hsep hs.1 hu2 hv2
  exact hs.2 w₁ w₂ hA.1 hA.2 hB.1 hB.2

lemma IsCOGBridge.glueAlongBridges_left {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (F : Set (Sym2 V))
    (hF_in_G1 : ∀ u v, s(u, v) ∈ F → G2.Adj u v → G1.Adj u v)
    (hsep : ∀ x ∈ S1, ∀ y ∈ S1, (G2.deleteEdges F).Reachable x y → x = y)
    {u v : V} (hb : IsCOGBridge G1 u v) :
    IsCOGBridge (G1 ⊔ G2) u v := by
  refine ⟨Or.inl hb.1, ?_⟩
  intro w ⟨huw, hvw⟩
  have hA := common_neighbor_glueAlongBridges_left h1 h2 F hF_in_G1 hsep hb.1 huw hvw
  exact hb.2 w hA

/-- Common neighbors of edges in `G2 \ F` are preserved under `glueAlongBridges`. -/
lemma common_neighbor_glueAlongBridges_right {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (h1 : SupportedOn G1 S1) (_h2 : SupportedOn G2 S2)
    (F : Set (Sym2 V))
    (hF_in_G1 : ∀ u v, s(u, v) ∈ F → G2.Adj u v → G1.Adj u v)
    (hsep : ∀ x ∈ S1, ∀ y ∈ S1, (G2.deleteEdges F).Reachable x y → x = y)
    {u v w : V} (huv : (G2.deleteEdges F).Adj u v)
    (huw : (G1 ⊔ G2).Adj u w) (hvw : (G1 ⊔ G2).Adj v w) :
    G2.Adj u w ∧ G2.Adj v w := by
  have hne : u ≠ v := G2.ne_of_adj (deleteEdges_adj.mp huv).1
  let H := G2.deleteEdges F
  have hto : ∀ a b, (G1 ⊔ G2).Adj a b → G1.Adj a b ∨ H.Adj a b := by
    intro a b hab
    rcases hab with h | h
    · exact Or.inl h
    · by_cases hF : s(a, b) ∈ F
      · exact Or.inl (hF_in_G1 a b hF h)
      · exact Or.inr (deleteEdges_adj.mpr ⟨h, hF⟩)
  rcases hto u w huw with hu1 | huH <;> rcases hto v w hvw with hv1 | hvH
  · exact (hne (hsep u (h1 hu1).1 v (h1 hv1).1 huv.reachable)).elim
  · have heq := hsep u (h1 hu1).1 w (h1 hu1).2 (huv.reachable.trans hvH.reachable)
    exact (G1.ne_of_adj hu1 heq).elim
  · have heq := hsep v (h1 hv1).1 w (h1 hv1).2 (huv.symm.reachable.trans huH.reachable)
    exact (G1.ne_of_adj hv1 heq).elim
  · exact ⟨(deleteEdges_adj.mp huH).1, (deleteEdges_adj.mp hvH).1⟩

lemma IsSide.glueAlongBridges_right {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (F : Set (Sym2 V))
    (hF_in_G1 : ∀ u v, s(u, v) ∈ F → G2.Adj u v → G1.Adj u v)
    (hsep : ∀ x ∈ S1, ∀ y ∈ S1, (G2.deleteEdges F).Reachable x y → x = y)
    {u v : V} (hs : IsSide G2 u v) (hnotF : s(u, v) ∉ F) :
    IsSide (G1 ⊔ G2) u v := by
  refine ⟨Or.inr hs.1, ?_⟩
  intro w₁ w₂ hu1 hv1 hu2 hv2
  have huv : (G2.deleteEdges F).Adj u v := deleteEdges_adj.mpr ⟨hs.1, hnotF⟩
  have hA := common_neighbor_glueAlongBridges_right h1 h2 F hF_in_G1 hsep huv hu1 hv1
  have hB := common_neighbor_glueAlongBridges_right h1 h2 F hF_in_G1 hsep huv hu2 hv2
  exact hs.2 w₁ w₂ hA.1 hA.2 hB.1 hB.2

lemma IsCOGBridge.glueAlongBridges_right {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2)
    (F : Set (Sym2 V))
    (hF_in_G1 : ∀ u v, s(u, v) ∈ F → G2.Adj u v → G1.Adj u v)
    (hsep : ∀ x ∈ S1, ∀ y ∈ S1, (G2.deleteEdges F).Reachable x y → x = y)
    {u v : V} (hb : IsCOGBridge G2 u v) (hnotF : s(u, v) ∉ F) :
    IsCOGBridge (G1 ⊔ G2) u v := by
  refine ⟨Or.inr hb.1, ?_⟩
  intro w ⟨huw, hvw⟩
  have huv : (G2.deleteEdges F).Adj u v := deleteEdges_adj.mpr ⟨hb.1, hnotF⟩
  have hA := common_neighbor_glueAlongBridges_right h1 h2 F hF_in_G1 hsep huv huw hvw
  exact hb.2 w hA

/-- Common neighbors of edges in `G1 \ {uv}` are preserved under side-to-side gluing along `uv`. -/
lemma common_neighbor_twoSum_left {V : Type*} {G1 G2 : SimpleGraph V} {S1 S2 : Set V} {u v : V}
    (h1 : SupportedOn G1 S1) (h2 : SupportedOn G2 S2) (hinter : S1 ∩ S2 ⊆ {u, v})
    (huv1 : G1.Adj u v)
    {a b w : V} (hab : G1.Adj a b) (hne : s(a, b) ≠ s(u, v))
    (haw : (G1 ⊔ G2).Adj a w) (hbw : (G1 ⊔ G2).Adj b w) :
    G1.Adj a w ∧ G1.Adj b w := by
  have ha1 : a ∈ S1 := (h1 hab).1
  have hb1 : b ∈ S1 := (h1 hab).2
  have ha_or_b : (a ≠ u ∧ a ≠ v) ∨ (b ≠ u ∧ b ≠ v) := by
    by_contra h
    push Not at h
    rcases h with ⟨ha', hb'⟩
    by_cases hau : a = u
    · by_cases hbu : b = u
      · exact G1.ne_of_adj hab (hau.trans hbu.symm)
      · exact hne (by simp [hau, hb' hbu])
    · have hav := ha' hau
      by_cases hbu : b = u
      · exact hne (by simp [hav, hbu, Sym2.eq_swap])
      · exact G1.ne_of_adj hab (hav.trans (hb' hbu).symm)
  rcases haw with haG1 | haG2 <;> rcases hbw with hbG1 | hbG2
  · exact ⟨haG1, hbG1⟩
  · have hb_in := hinter ⟨hb1, (h2 hbG2).1⟩
    have hw_in := hinter ⟨(h1 haG1).2, (h2 hbG2).2⟩
    have hbw_ne := G2.ne_of_adj hbG2
    rcases hb_in with rfl | rfl <;> rcases hw_in with rfl | rfl
    · exact (hbw_ne rfl).elim
    · exact ⟨haG1, huv1⟩
    · exact ⟨haG1, huv1.symm⟩
    · exact (hbw_ne rfl).elim
  · have ha_in := hinter ⟨ha1, (h2 haG2).1⟩
    have hw_in := hinter ⟨(h1 hbG1).2, (h2 haG2).2⟩
    have haw_ne := G2.ne_of_adj haG2
    rcases ha_in with rfl | rfl <;> rcases hw_in with rfl | rfl
    · exact (haw_ne rfl).elim
    · exact ⟨huv1, hbG1⟩
    · exact ⟨huv1.symm, hbG1⟩
    · exact (haw_ne rfl).elim
  · have ha_in := hinter ⟨ha1, (h2 haG2).1⟩
    have hb_in := hinter ⟨hb1, (h2 hbG2).1⟩
    rcases ha_or_b with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rcases ha_in with h | h; exact (h1' h).elim; exact (h2' h).elim
    · rcases hb_in with h | h; exact (h1' h).elim; exact (h2' h).elim

end Gluing

end OuterplanarPartition
