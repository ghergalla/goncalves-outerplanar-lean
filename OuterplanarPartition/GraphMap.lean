import OuterplanarPartition.Outerplanar
import OuterplanarPartition.DartMapOps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Genus-0 Combinatorial Embeddings of Finite Simple Graphs

This module connects abstract `DartMap`s to `SimpleGraph V`:
1. `GraphDart G`, `GenusZeroMap G`, `IsPlanar G`, `GenusZeroMap.mirror`, `IsPlanar.mono`.
2. `not_isPlanar_K5`: no finite simple planar graph contains `K_5`.
3. `GenusZeroMap.insertEdge_sameFace`, `insertEdge_diffComp`, `insertLeaf`, and `insertApexIntoFace`
   (attaching a new apex vertex inside any face to an arbitrary subset of vertices on that face).
4. **Outerplanarity Equivalence**:
   - `isOuterplanar_iff_planar_apex`: `IsOuterplanar G ↔ IsPlanar (apexGraph G)`,
   - `isOuterplanar_of_all_verts_on_face`: if a `GenusZeroMap G` has a face touching every
     non-isolated vertex of `G`, then `IsOuterplanar G`.
5. **`triangulateGenusZeroMap`**: every finite simple planar graph on `|V| ≥ 3` vertices embeds as
   a subgraph of a connected genus-0 simple triangulation (all faces triangles).
-/

namespace OuterplanarPartition

open Equiv SimpleGraph
open scoped Classical

noncomputable section

section GraphMapDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed darts of a simple graph `G`: ordered pairs `(u, v)` with `G.Adj u v`. -/
def GraphDart (G : SimpleGraph V) := { p : V × V // G.Adj p.1 p.2 }

instance instFintypeGraphDart (G : SimpleGraph V) : Fintype (GraphDart G) :=
  @Subtype.fintype (V × V) (fun p => G.Adj p.1 p.2) (fun _ => Classical.propDecidable _) _

instance instDecidableEqGraphDart (G : SimpleGraph V) : DecidableEq (GraphDart G) :=
  Subtype.instDecidableEq

/-- Reversal involution on `GraphDart G`: `(u, v) ↦ (v, u)`. -/
def dartAlpha (G : SimpleGraph V) : Perm (GraphDart G) where
  toFun d := ⟨(d.1.2, d.1.1), (G.adj_comm _ _).mp d.2⟩
  invFun d := ⟨(d.1.2, d.1.1), (G.adj_comm _ _).mp d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] [DecidableEq V] in
lemma dartAlpha_inv (G : SimpleGraph V) (d : GraphDart G) :
    dartAlpha G (dartAlpha G d) = d := rfl

omit [Fintype V] [DecidableEq V] in
lemma dartAlpha_no_fix (G : SimpleGraph V) (d : GraphDart G) :
    dartAlpha G d ≠ d := fun h =>
  G.ne_of_adj d.2 (congrArg (fun x : GraphDart G => x.1.1) h).symm

/-- Build the underlying `DartMap (GraphDart G)` from a vertex rotation `σ`. -/
def toDartMapOfSigma (G : SimpleGraph V) (σ : Perm (GraphDart G)) : DartMap (GraphDart G) where
  α := dartAlpha G
  σ := σ
  α_inv := dartAlpha_inv G
  α_no_fix := dartAlpha_no_fix G

/-- A genus-0 combinatorial embedding (rotation system) of a finite simple graph `G`:
- `σ` rotates outgoing darts CCW around each vertex (`(σ d).1.1 = d.1.1`),
- `σ` is transitive on the outgoing darts at each vertex (so non-isolated vertices = `σ`-orbits),
- the resulting combinatorial map has genus 0 (`|V_active| - |E| + |F| = 2 C_active`). -/
structure GenusZeroMap (G : SimpleGraph V) where
  σ : Perm (GraphDart G)
  σ_fst : ∀ d : GraphDart G, (σ d).1.1 = d.1.1
  σ_trans : ∀ d₁ d₂ : GraphDart G, d₁.1.1 = d₂.1.1 → σ.SameCycle d₁ d₂
  genus_zero : (toDartMapOfSigma G σ).IsGenusZero

/-- A finite simple graph `G` is **planar** iff it admits a genus-0 combinatorial map. -/
def IsPlanar (G : SimpleGraph V) : Prop := Nonempty (GenusZeroMap G)

namespace GenusZeroMap

variable {G : SimpleGraph V}

/-- Underlying `DartMap` of a `GenusZeroMap`. -/
def toDartMap (M : GenusZeroMap G) : DartMap (GraphDart G) :=
  toDartMapOfSigma G M.σ

/-- Face permutation `φ = σ⁻¹ * α` (face interior lies on the LEFT of each dart). -/
def φ (M : GenusZeroMap G) : Perm (GraphDart G) := M.toDartMap.φ

lemma φ_fst (M : GenusZeroMap G) (d : GraphDart G) : (M.φ d).1.1 = d.1.2 := by
  have h1 : (M.σ (M.φ d)).1.1 = (M.φ d).1.1 := M.σ_fst (M.φ d)
  have h2 : M.σ (M.φ d) = dartAlpha G d := by simp [φ, toDartMap, toDartMapOfSigma, DartMap.φ]
  rw [h2] at h1
  exact h1.symm

lemma σ_inv_fst (M : GenusZeroMap G) (d : GraphDart G) : (M.σ⁻¹ d).1.1 = d.1.1 := by
  simpa using (M.σ_fst (M.σ⁻¹ d)).symm

lemma sameCycle_σ_iff (M : GenusZeroMap G) (d₁ d₂ : GraphDart G) :
    M.σ.SameCycle d₁ d₂ ↔ d₁.1.1 = d₂.1.1 := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, M.σ_fst]; exact ih
  · exact M.σ_trans d₁ d₂

/-- Mirror orientation of a genus-0 embedding (`σ ↦ σ⁻¹`). -/
def mirror (M : GenusZeroMap G) : GenusZeroMap G where
  σ := M.σ⁻¹
  σ_fst := M.σ_inv_fst
  σ_trans d₁ d₂ h := Perm.sameCycle_inv.mpr (M.σ_trans d₁ d₂ h)
  genus_zero := by
    change M.toDartMap.mirror.IsGenusZero
    exact (M.toDartMap.mirror_isGenusZero_iff).mpr M.genus_zero

/-- Active (non-isolated) vertices of `G`. -/
noncomputable def activeVerts (G : SimpleGraph V) : Finset V :=
  by classical exact Finset.univ.filter (fun v : V => ∃ w : V, G.Adj v w)

lemma toDartMap_numVerts (M : GenusZeroMap G) :
    M.toDartMap.numVerts = (activeVerts G).card := by
  classical
  simp only [DartMap.numVerts, numOrbits, activeVerts]
  -- Bijection between `σ`-orbits and `activeVerts G` via source vertex `d ↦ d.1.1`
  let orbOf : V → Finset (GraphDart G) := fun v =>
    Finset.univ.filter (fun d : GraphDart G => d.1.1 = v)
  have horb_eq : ∀ d : GraphDart G, orbitSet M.σ d = orbOf d.1.1 := fun d => by
    ext x
    simp only [mem_orbitSet, orbOf, Finset.mem_filter, Finset.mem_univ, true_and,
               M.sameCycle_σ_iff, eq_comm]
  have hmap : Finset.univ.image (orbitSet M.σ) = (activeVerts G).image orbOf := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, activeVerts, Finset.mem_filter]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d.1.1, ⟨d.1.2, d.2⟩, (horb_eq d).symm⟩
    · rintro ⟨v, ⟨w, hvw⟩, rfl⟩
      exact ⟨⟨(v, w), hvw⟩, horb_eq ⟨(v, w), hvw⟩⟩
  have hinj : Set.InjOn orbOf (activeVerts G : Set V) := by
    intro u hu v hv huv
    simp only [activeVerts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨w, huw⟩
    have hd : (⟨(u, w), huw⟩ : GraphDart G) ∈ orbOf u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [huv] at hd
    exact (Finset.mem_filter.mp hd).2
  change (Finset.univ.image (orbitSet M.σ)).card = (activeVerts G).card
  rw [hmap, Finset.card_image_of_injOn hinj]

lemma toDartMap_numEdges (M : GenusZeroMap G) :
    M.toDartMap.numEdges = G.edgeFinset.card := by
  classical
  have h1 : 2 * M.toDartMap.numEdges = Fintype.card (GraphDart G) :=
    two_mul_numOrbits_involution M.toDartMap.α_inv M.toDartMap.α_no_fix
  -- Relate `Fintype.card (GraphDart G)` to `2 * G.edgeFinset.card` via `sum_degrees_eq_twice_card_edges`
  have h2 : Fintype.card (GraphDart G) = ∑ v : V, (G.neighborFinset v).card := by
    have heq : Fintype.card (GraphDart G) =
        (Finset.univ.biUnion fun v : V => (G.neighborFinset v).map
          ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
      have hsub : Fintype.card (GraphDart G) =
          (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card := by
        change Fintype.card { p : V × V // G.Adj p.1 p.2 } = _
        convert Fintype.card_subtype (fun p : V × V => G.Adj p.1 p.2)
      rw [hsub]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                 Finset.mem_map, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h; exact ⟨u, v, h, rfl⟩
      · rintro ⟨a, b, hab, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hab
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v _; exact Finset.card_map _
    · intro u _ v _ huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h⟩
      exact huv (Prod.mk.inj h).1.symm
  have h3 := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, G.degree v = (G.neighborFinset v).card := fun _ => rfl
  simp only [hdeg] at h3
  omega

lemma toDartMap_mapReach_iff (M : GenusZeroMap G) (d₁ d₂ : GraphDart G) :
    M.toDartMap.MapReach d₁ d₂ ↔ G.Reachable d₁.1.1 d₂.1.1 := by
  constructor
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      rcases hbc with rfl | rfl
      · exact ih.trans (SimpleGraph.Adj.reachable b.2)
      · exact (M.σ_fst b).symm ▸ ih
  · intro h
    obtain ⟨w⟩ := h
    suffices ∀ (u v : V) (p : G.Walk u v) (du dv : GraphDart G),
        du.1.1 = u → dv.1.1 = v → M.toDartMap.MapReach du dv from
      this d₁.1.1 d₂.1.1 w d₁ d₂ rfl rfl
    intro u v p
    induction p with
    | nil =>
      intro du dv hu hv
      exact M.toDartMap.mapReach_of_sameCycle_σ (M.σ_trans du dv (hu.trans hv.symm))
    | @cons a b c hab p' ih =>
      intro du dv ha hc
      let dab : GraphDart G := ⟨(a, b), hab⟩
      let dba : GraphDart G := ⟨(b, a), (G.adj_comm _ _).mp hab⟩
      have h1 : M.toDartMap.MapReach du dab :=
        M.toDartMap.mapReach_of_sameCycle_σ (M.σ_trans du dab ha)
      have h2 : M.toDartMap.MapReach dab dba := M.toDartMap.mapReach_α dab
      have h3 : M.toDartMap.MapReach dba dv := ih dba dv rfl hc
      exact M.toDartMap.mapReach_trans h1 (M.toDartMap.mapReach_trans h2 h3)

/-- In a simple graph map, no face has length 1 (`M.φ d ≠ d`). -/
lemma φ_ne_self (M : GenusZeroMap G) (d : GraphDart G) : M.φ d ≠ d := by
  intro h
  have h1 := congrArg (fun x : GraphDart G => x.1.1) h
  rw [M.φ_fst] at h1
  exact G.ne_of_adj d.2 h1.symm

/-- If `M.φ (M.φ d) = d`, then `d.1.2` has degree 1 (`M.σ (dartAlpha G d) = dartAlpha G d`). -/
lemma φ_sq_eq_self_imp_deg_one (M : GenusZeroMap G) (d : GraphDart G)
    (h : M.φ (M.φ d) = d) : M.σ (dartAlpha G d) = dartAlpha G d := by
  have hfst1 : (M.φ d).1.1 = d.1.2 := M.φ_fst d
  have hsnd1 : (M.φ d).1.2 = d.1.1 := by
    have := M.φ_fst (M.φ d)
    rw [h] at this; exact this.symm
  have hφ_eq : M.φ d = dartAlpha G d := Subtype.ext (Prod.ext hfst1 hsnd1)
  have hσ : M.σ (M.φ d) = dartAlpha G d := by simp [φ, toDartMap, toDartMapOfSigma, DartMap.φ]
  rwa [hφ_eq] at hσ

/-- In a connected simple graph on `|V| ≥ 3` vertices, EVERY face has at least 3 darts! -/
lemma face_card_ge_three_of_connected (M : GenusZeroMap G) (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) (d : GraphDart G) :
    3 ≤ (orbitSet M.φ d).card := by
  classical
  have hne1 : M.φ d ≠ d := M.φ_ne_self d
  have hne2 : M.φ (M.φ d) ≠ d := by
    intro hsq
    have h1 : M.σ (dartAlpha G d) = dartAlpha G d := M.φ_sq_eq_self_imp_deg_one d hsq
    have h2 : M.σ d = d := by
      have hsq' : M.φ (M.φ (M.φ d)) = M.φ d := congrArg (⇑M.φ) hsq
      have hφ_eq : M.φ d = dartAlpha G d := by
        apply Subtype.ext; exact Prod.ext (M.φ_fst d) (by have := M.φ_fst (M.φ d); rw [hsq] at this; exact this.symm)
      rw [hφ_eq] at hsq'
      simpa [dartAlpha_inv] using M.φ_sq_eq_self_imp_deg_one (dartAlpha G d) hsq'
    -- Both endpoints `d.1.1` and `d.1.2` have degree 1! So no third vertex can be reachable from `d.1.1`.
    have hex : ∃ w : V, w ≠ d.1.1 ∧ w ≠ d.1.2 := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {d.1.1, d.1.2} := fun w _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : w = d.1.1
        · exact Or.inl h1
        · exact Or.inr (hall w h1)
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      have := Finset.card_le_two (a := d.1.1) (b := d.1.2)
      omega
    rcases hex with ⟨w, hw1, hw2⟩
    obtain ⟨p⟩ := hconn d.1.1 w
    -- Every neighbor of `d.1.1` is `d.1.2`, and every neighbor of `d.1.2` is `d.1.1`!
    have hnbr1 : ∀ x, G.Adj d.1.1 x → x = d.1.2 := fun x hx => by
      have hs : M.σ.SameCycle d ⟨(d.1.1, x), hx⟩ := M.σ_trans d ⟨(d.1.1, x), hx⟩ rfl
      obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
      have hpow : ∀ j : ℕ, (M.σ ^ j) d = d := by
        intro j; induction j with | zero => simp | succ m ih => rw [pow_succ', Perm.mul_apply, ih, h2]
      have heq : d = ⟨(d.1.1, x), hx⟩ := (hpow k).symm.trans hk
      exact (congrArg (fun z : GraphDart G => z.1.2) heq).symm
    have hnbr2 : ∀ x, G.Adj d.1.2 x → x = d.1.1 := fun x hx => by
      have hs : M.σ.SameCycle (dartAlpha G d) ⟨(d.1.2, x), hx⟩ := M.σ_trans (dartAlpha G d) ⟨(d.1.2, x), hx⟩ rfl
      obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
      have hpow : ∀ j : ℕ, (M.σ ^ j) (dartAlpha G d) = dartAlpha G d := by
        intro j; induction j with | zero => simp | succ m ih => rw [pow_succ', Perm.mul_apply, ih, h1]
      have heq : dartAlpha G d = ⟨(d.1.2, x), hx⟩ := (hpow k).symm.trans hk
      exact (congrArg (fun z : GraphDart G => z.1.2) heq).symm
    suffices ∀ (u v : V) (q : G.Walk u v), (u = d.1.1 ∨ u = d.1.2) → (v = d.1.1 ∨ v = d.1.2) by
      rcases this d.1.1 w p (Or.inl rfl) with rfl | rfl
      · exact hw1 rfl
      · exact hw2 rfl
    intro u v q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (hnbr1 b hab))
      · exact ih (Or.inl (hnbr2 b hab))
  have hne3 : M.φ (M.φ d) ≠ M.φ d := fun h => hne1 (M.φ.injective h)
  have hsub : ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart G)) ⊆ orbitSet M.φ d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_orbitSet]
    rcases hx with rfl | rfl | rfl
    · exact Perm.SameCycle.rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, by change (M.φ * M.φ) d = M.φ (M.φ d); rfl⟩
  have h3 : ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart G)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm]),
        Finset.card_pair hne3.symm]
  calc 3 = ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart G)).card := h3.symm
    _ ≤ (orbitSet M.φ d).card := Finset.card_le_card hsub

/-- If every face has at least 3 darts, then `3 * |F| ≤ 2 * |E|`. -/
lemma three_mul_numFaces_le_two_mul_numEdges (M : GenusZeroMap G)
    (hge3 : ∀ d : GraphDart G, 3 ≤ (orbitSet M.φ d).card) :
    3 * M.toDartMap.numFaces ≤ 2 * M.toDartMap.numEdges := by
  classical
  have hdisj : ((Finset.univ.image (orbitSet M.φ)) : Set (Finset (GraphDart G))).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨x₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    apply hne
    rw [orbitSet_eq_iff]
    exact (mem_orbitSet.mp hz1).trans (mem_orbitSet.mp hz2).symm
  have hbiUnion : (Finset.univ.image (orbitSet M.φ)).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨orbitSet M.φ x, ⟨x, rfl⟩, mem_orbitSet_self M.φ x⟩
  have hsum := Finset.card_biUnion (s := Finset.univ.image (orbitSet M.φ)) (t := id) (by
    intro a ha b hb hab; exact hdisj ha hb hab)
  rw [hbiUnion, Finset.card_univ] at hsum
  simp only [id_eq] at hsum
  have hbound : ∑ S ∈ Finset.univ.image (orbitSet M.φ), 3 ≤
      ∑ S ∈ Finset.univ.image (orbitSet M.φ), S.card := by
    apply Finset.sum_le_sum
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨d, _, rfl⟩
    exact hge3 d
  rw [Finset.sum_const, smul_eq_mul, ← hsum] at hbound
  have h2E : 2 * M.toDartMap.numEdges = Fintype.card (GraphDart G) :=
    two_mul_numOrbits_involution M.toDartMap.α_inv M.toDartMap.α_no_fix
  change 3 * (Finset.univ.image (orbitSet M.φ)).card ≤ 2 * M.toDartMap.numEdges
  omega

/-- Deleting a single edge `{u, v}` from a `GenusZeroMap G` yields a `GenusZeroMap (G.deleteEdges {s(u, v)})`. -/
noncomputable def deleteEdge (M : GenusZeroMap G) {u v : V} (huv : G.Adj u v) :
    GenusZeroMap (G.deleteEdges {s(u, v)}) :=
  let d₀ : GraphDart G := ⟨(u, v), huv⟩
  let H := G.deleteEdges {s(u, v)}
  let e : { x : GraphDart G // x ≠ d₀ ∧ x ≠ M.toDartMap.α d₀ } ≃ GraphDart H :=
    { toFun := fun ⟨⟨(a, b), hab⟩, h1, h2⟩ =>
        ⟨(a, b), by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hab, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h1 rfl
          · exact h2 rfl⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ =>
        have hdel := SimpleGraph.deleteEdges_adj.mp hab
        ⟨⟨(a, b), hdel.1⟩,
          fun h => hdel.2 (by
            have h1 := congrArg (fun z : GraphDart G => z.1) h
            simp only [d₀, Prod.mk.injEq] at h1
            simp [h1.1, h1.2]),
          fun h => hdel.2 (by
            have h1 : (a, b) = (v, u) := congrArg (fun z : GraphDart G => z.1) h
            rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
            simp [Sym2.eq_swap])⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let M_del := (M.toDartMap.deleteEdge d₀).equivCongr e
  have hM_α : M_del.α = dartAlpha H := by
    apply Equiv.Perm.ext; intro d
    apply Subtype.ext
    change ((M.toDartMap.deleteEdge d₀).α (e.symm d)).1.1 = (d.1.2, d.1.1)
    rw [M.toDartMap.deleteEdge_α_val d₀]
    rcases d with ⟨⟨a, b⟩, hab⟩; rfl
  have hσ_fst : ∀ d : GraphDart H, (M_del.σ d).1.1 = d.1.1 := by
    intro d
    let x := e.symm d
    have hval : (M_del.σ d).1 = (M.toDartMap.deleteEdgeSigmaExt d₀ x.1).1 := rfl
    rw [hval]
    have hsame : M.σ.SameCycle x.1 (M.toDartMap.deleteEdgeSigmaExt d₀ x.1) := by
      have hreach : M.toDartMap.MapReach x.1 (M.toDartMap.deleteEdgeSigmaExt d₀ x.1) := by
        have := M.toDartMap.deleteEdge_mapReach_imp d₀ ((M.toDartMap.deleteEdge d₀).mapReach_σ x)
        exact this
      -- Even simpler: direct check that `deleteEdgeSigmaExt` preserves `d.1.1`!
      let σ₁ : Perm (GraphDart G) := swap d₀ (M.σ d₀) * M.σ
      have hσ₁_fst : ∀ z : GraphDart G, (σ₁ z).1.1 = z.1.1 := fun z => by
        dsimp only [σ₁]; rw [Perm.mul_apply]
        by_cases h1 : M.σ z = d₀
        · rw [h1, swap_apply_left, M.σ_fst, ← h1, M.σ_fst]
        · by_cases h2 : M.σ z = M.σ d₀
          · rw [h2, swap_apply_right, ← M.σ_fst d₀, ← h2, M.σ_fst]
          · rw [swap_apply_of_ne_of_ne h1 h2, M.σ_fst]
      have hσ₂_fst : ∀ z : GraphDart G, (M.toDartMap.deleteEdgeSigmaExt d₀ z).1.1 = z.1.1 := fun z => by
        change ((swap (dartAlpha G d₀) (σ₁ (dartAlpha G d₀)) * σ₁) z).1.1 = z.1.1
        rw [Perm.mul_apply]
        by_cases h1 : σ₁ z = dartAlpha G d₀
        · rw [h1, swap_apply_left, hσ₁_fst, ← h1, hσ₁_fst]
        · by_cases h2 : σ₁ z = σ₁ (dartAlpha G d₀)
          · rw [h2, swap_apply_right, ← hσ₁_fst (dartAlpha G d₀), ← h2, hσ₁_fst]
          · rw [swap_apply_of_ne_of_ne h1 h2, hσ₁_fst]
      exact M.σ_trans _ _ (hσ₂_fst x.1).symm
    exact (M.sameCycle_σ_iff _ _).mp hsame.symm
  have hσ_trans : ∀ d₁ d₂ : GraphDart H, d₁.1.1 = d₂.1.1 → M_del.σ.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    have hsame0 : M.σ.SameCycle (e.symm d₁).1 (e.symm d₂).1 := M.σ_trans _ _ hfst
    have hsame1 : (swap d₀ (M.σ d₀) * M.σ).SameCycle (e.symm d₁).1 (e.symm d₂).1 :=
      sameCycle_swap_excise (e.symm d₁).2.1 (e.symm d₂).2.1 hsame0
    have hsame2 : (M.toDartMap.deleteEdgeSigmaExt d₀).SameCycle (e.symm d₁).1 (e.symm d₂).1 :=
      sameCycle_swap_excise (e.symm d₁).2.2 (e.symm d₂).2.2 hsame1
    have hsame_del : (M.toDartMap.deleteEdge d₀).σ.SameCycle (e.symm d₁) (e.symm d₂) := by
      dsimp only [DartMap.deleteEdge]
      exact Perm.sameCycle_subtypePerm.mpr hsame2
    have hsame_congr : M_del.σ.SameCycle (e (e.symm d₁)) (e (e.symm d₂)) := by
      obtain ⟨k, hk⟩ := hsame_del.exists_nat_pow_eq
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast]
      have hpow : ∀ n : ℕ, (M_del.σ ^ n) (e (e.symm d₁)) = e (((M.toDartMap.deleteEdge d₀).σ ^ n) (e.symm d₁)) := by
        intro n; induction n with
        | zero => rfl
        | succ m ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]; simp [M_del, DartMap.equivCongr]
      rw [hpow, hk]
    simpa using hsame_congr
  { σ := M_del.σ
    σ_fst := hσ_fst
    σ_trans := hσ_trans
    genus_zero := by
      have hG' : M_del.IsGenusZero :=
        (DartMap.equivCongr_isGenusZero e _).mpr (M.genus_zero.deleteEdge d₀)
      have heq : toDartMapOfSigma H M_del.σ = M_del := by
        have htype : ∀ (A B : DartMap (GraphDart H)), A.α = B.α → A.σ = B.σ → A = B := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        exact htype _ _ hM_α.symm rfl
      rwa [heq] }

end GenusZeroMap

/-- **Subgraph Monotonicity of Planarity**: every subgraph of a planar graph is planar! -/
theorem IsPlanar.mono {G H : SimpleGraph V} (hle : H ≤ G) (hG : IsPlanar G) : IsPlanar H := by
  classical
  suffices ∀ (k : ℕ) (G : SimpleGraph V), H ≤ G → (G.edgeFinset \ H.edgeFinset).card = k →
      IsPlanar G → IsPlanar H from this _ G hle rfl hG
  intro k
  induction k with
  | zero =>
    intro G hle hcard hG
    have heq : G = H := by
      ext u v
      constructor
      · intro huv
        have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
        have hnot : s(u, v) ∉ G.edgeFinset \ H.edgeFinset := by
          rw [Finset.card_eq_zero.mp hcard]; simp
        exact SimpleGraph.mem_edgeFinset.mp (by
          by_contra hnotH; exact hnot (Finset.mem_sdiff.mpr ⟨hmem, hnotH⟩))
      · exact fun huv => hle huv
    exact heq ▸ hG
  | succ m ih =>
    intro G hle hcard ⟨M⟩
    have hne : (G.edgeFinset \ H.edgeFinset).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    rcases Finset.mem_sdiff.mp he with ⟨heG, heNotH⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      let G' := G.deleteEdges {s(u, v)}
      have hle' : H ≤ G' := fun a b hab => by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hle hab, ?_⟩
        intro hmem
        simp only [Set.mem_singleton_iff] at hmem
        exact heNotH (hmem ▸ SimpleGraph.mem_edgeFinset.mpr hab)
      have hcard' : (G'.edgeFinset \ H.edgeFinset).card = m := by
        have hsdiff : G'.edgeFinset \ H.edgeFinset = (G.edgeFinset \ H.edgeFinset).erase s(u, v) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_edgeFinset, G',
                     SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          tauto
        rw [hsdiff, Finset.card_erase_of_mem he]; omega
      exact ih G' hle' (by convert hcard') ⟨M.deleteEdge huv⟩

/-- **`K_5` Non-Planarity**: no finite simple planar graph contains a 5-clique! -/
theorem not_isPlanar_K5 {G : SimpleGraph V} {S : Finset V} (hcard : S.card = 5)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) : ¬ IsPlanar G := by
  classical
  intro hG
  -- Restrict to the 5-clique subgraph `K` on `S`
  let K : SimpleGraph V :=
    { Adj := fun u v => u ∈ S ∧ v ∈ S ∧ u ≠ v
      symm := ⟨fun _ _ ⟨hu, hv, hne⟩ => ⟨hv, hu, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hne⟩ => hne rfl⟩ }
  have hle : K ≤ G := fun _ _ ⟨hu, hv, hne⟩ => hclique _ hu _ hv hne
  obtain ⟨M⟩ := hG.mono hle
  -- Compute exact `V, E, C` of `M.toDartMap`
  have hact : GenusZeroMap.activeVerts K = S := by
    ext v
    simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hv, _, _⟩; exact hv
    · intro hv
      have hne : (S.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, hcard]; omega)
      obtain ⟨w, hw⟩ := hne
      rcases Finset.mem_erase.mp hw with ⟨hwv, hwS⟩
      exact ⟨w, hv, hwS, hwv.symm⟩
  have hV : M.toDartMap.numVerts = 5 := by rw [M.toDartMap_numVerts, hact, hcard]
  have hdeg : ∀ v : V, (K.neighborFinset v).card = if v ∈ S then 4 else 0 := by
    intro v
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte]
      have heq : K.neighborFinset v = S.erase v := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, K, hv, true_and]; tauto
      rw [heq, Finset.card_erase_of_mem hv, hcard]
    · simp only [hv, ↓reduceIte]
      have heq : K.neighborFinset v = ∅ := by
        ext w; simp [SimpleGraph.mem_neighborFinset, K, hv]
      rw [heq]; simp
  have hE : M.toDartMap.numEdges = 10 := by
    rw [M.toDartMap_numEdges]
    have hsum := K.sum_degrees_eq_twice_card_edges
    have hsum' : ∑ v : V, K.degree v = ∑ v : V, if v ∈ S then 4 else 0 :=
      Finset.sum_congr rfl (fun v _ => by rw [← K.card_neighborFinset_eq_degree]; convert hdeg v)
    have hsum2 : (∑ v : V, if v ∈ S then 4 else 0) = 20 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hcard]
    rw [hsum', hsum2] at hsum
    have hK : K.edgeFinset.card = 10 := by omega
    convert hK
  -- `M.toDartMap` is connected (`numComps = 1`)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hS_ne
  have hS_ne2 : (S.erase v₀).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv₀, hcard]; omega)
  obtain ⟨v₁, hv₁⟩ := hS_ne2
  rcases Finset.mem_erase.mp hv₁ with ⟨hv₁0, hv₁S⟩
  have : Nonempty (GraphDart K) := ⟨⟨(v₀, v₁), hv₀, hv₁S, hv₁0.symm⟩⟩
  have hC : M.toDartMap.numComps = 1 := by
    apply DartMap.numComps_eq_one_of_connected
    intro d₁ d₂
    rw [M.toDartMap_mapReach_iff]
    by_cases h : d₁.1.1 = d₂.1.1
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨d₁.2.1, d₂.2.1, h⟩
  -- Every face of `K` has length ≥ 3 (every active vertex has degree 4 ≥ 2)
  have hge3 : ∀ d : GraphDart K, 3 ≤ (orbitSet M.φ d).card := by
    intro d
    have hne1 : M.φ d ≠ d := M.φ_ne_self d
    have hne2 : M.φ (M.φ d) ≠ d := by
      intro hsq
      have hfix := M.φ_sq_eq_self_imp_deg_one d hsq
      -- Then `d.1.2` has degree 1, contradicting `(K.neighborFinset d.1.2).card = 4`!
      have hle1 : (K.neighborFinset d.1.2).card ≤ 1 := by
        have hsub : K.neighborFinset d.1.2 ⊆ {d.1.1} := by
          intro x hx
          have hax : K.Adj d.1.2 x := (SimpleGraph.mem_neighborFinset K _ _).mp hx
          have hs : M.σ.SameCycle (dartAlpha K d) ⟨(d.1.2, x), hax⟩ := M.σ_trans _ _ rfl
          obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
          have hpow : ∀ j : ℕ, (M.σ ^ j) (dartAlpha K d) = dartAlpha K d := by
            intro j; induction j with | zero => simp | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
          have heq : dartAlpha K d = ⟨(d.1.2, x), hax⟩ := (hpow k).symm.trans hk
          exact Finset.mem_singleton.mpr (congrArg (fun z : GraphDart K => z.1.2) heq).symm
        exact (Finset.card_le_card hsub).trans (by simp)
      have h4 : (K.neighborFinset d.1.2).card = 4 := by simp only [hdeg, d.2.2.1, ↓reduceIte]
      omega
    have hne3 : M.φ (M.φ d) ≠ M.φ d := fun h => hne1 (M.φ.injective h)
    have hsub : ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart K)) ⊆ orbitSet M.φ d := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_orbitSet]
      rcases hx with rfl | rfl | rfl
      · exact Perm.SameCycle.rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, by change (M.φ * M.φ) d = M.φ (M.φ d); rfl⟩
    have h3 : ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart K)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm]),
          Finset.card_pair hne3.symm]
    calc 3 = ({d, M.φ d, M.φ (M.φ d)} : Finset (GraphDart K)).card := h3.symm
      _ ≤ (orbitSet M.φ d).card := Finset.card_le_card hsub
  have h3F := M.three_mul_numFaces_le_two_mul_numEdges hge3
  have hG0 : M.toDartMap.IsGenusZero := M.genus_zero
  unfold DartMap.IsGenusZero DartMap.eulerChar at hG0
  omega

end GraphMapDef

/-! ### Lifting `DartMap` Edge / Leaf Insertion to `GenusZeroMap` -/
section GraphInsert

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding a single edge `{u, v}` (`u ≠ v`, `¬ G.Adj u v`) to `G`. -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

omit [Fintype V] [DecidableEq V] in
lemma addEdge_adj {G : SimpleGraph V} {u v a b : V} (hne : u ≠ v) :
    (addEdge G u v).Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
             Sym2.eq_iff]
  constructor
  · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩

omit [Fintype V] [DecidableEq V] in
lemma le_addEdge (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v := le_sup_left

lemma addEdge_card_edges {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (addEdge G u v).edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  have heq : (addEdge G u v).edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert, addEdge_adj hne, Sym2.eq_iff]
      tauto
  rw [heq, Finset.card_insert_of_notMem (by simp [hnadj])]

/-- Equivalence `GraphDart G ⊕ Bool ≃ GraphDart (addEdge G u v)` for a new edge `{u, v}`. -/
def addEdgeDartEquiv (G : SimpleGraph V) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    GraphDart G ⊕ Bool ≃ GraphDart (addEdge G u v) where
  toFun
    | Sum.inl d => ⟨d.1, (le_addEdge G u v) d.2⟩
    | Sum.inr false => ⟨(u, v), (addEdge_adj hne).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | Sum.inr true => ⟨(v, u), (addEdge_adj hne).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  invFun d :=
    if h1 : d.1 = (u, v) then Sum.inr false
    else if h2 : d.1 = (v, u) then Sum.inr true
    else Sum.inl ⟨d.1, by
      have hadj := (addEdge_adj hne).mp d.2
      rcases hadj with hG | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hG
      · exact (h1 (Prod.ext ha hb)).elim
      · exact (h2 (Prod.ext ha hb)).elim⟩
  left_inv z := by
    rcases z with ⟨⟨a, b⟩, hab⟩ | b
    · have h1 : (a, b) ≠ (u, v) := fun h => hnadj (by cases h; exact hab)
      have h2 : (a, b) ≠ (v, u) := fun h => hnadj (by cases h; exact (G.adj_comm _ _).mp hab)
      simp [h1, h2]
    · cases b
      · simp
      · have hne' : (v, u) ≠ (u, v) := fun h => hne (Prod.mk.inj h).1.symm
        simp [hne']
  right_inv d := by
    apply Subtype.ext
    rcases d with ⟨⟨a, b⟩, hab⟩
    by_cases h1 : (a, b) = (u, v)
    · cases h1; simp
    · by_cases h2 : (a, b) = (v, u)
      · cases h2; simp [h1]
      · simp [h1, h2]

/-- Transport any genus-0 `DartMap (GraphDart G ⊕ Bool)` whose `α` is `sumCongr (dartAlpha G) (swap false true)`
to a `GenusZeroMap (addEdge G u v)`. -/
def genusZeroMapOfSumMap {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (M' : DartMap (GraphDart G ⊕ Bool))
    (hα : M'.α = Equiv.Perm.sumCongr (dartAlpha G) (swap false true))
    (hG0 : M'.IsGenusZero)
    (hσ_fst : ∀ d : GraphDart (addEdge G u v),
      ((M'.equivCongr (addEdgeDartEquiv G hne hnadj)).σ d).1.1 = d.1.1)
    (hσ_trans : ∀ d₁ d₂ : GraphDart (addEdge G u v), d₁.1.1 = d₂.1.1 →
      (M'.equivCongr (addEdgeDartEquiv G hne hnadj)).σ.SameCycle d₁ d₂) :
    GenusZeroMap (addEdge G u v) :=
  let e := addEdgeDartEquiv G hne hnadj
  let M_eq := M'.equivCongr e
  { σ := M_eq.σ
    σ_fst := hσ_fst
    σ_trans := hσ_trans
    genus_zero := by
      have hα_eq : M_eq.α = dartAlpha (addEdge G u v) := by
        apply Equiv.Perm.ext; intro x
        apply Subtype.ext
        have h1 : M_eq.α x = e (M'.α (e.symm x)) := by
          have := (show M_eq.α (e (e.symm x)) = e (M'.α (e.symm x)) by simp [M_eq, DartMap.equivCongr])
          simpa using this
        rw [h1, hα]
        rcases he : e.symm x with d | c
        · have hpair : x.1 = d.1 := by
            have := congrArg (fun z : GraphDart (addEdge G u v) => z.1) (Equiv.apply_symm_apply e x)
            rw [he] at this; exact this.symm
          change (d.1.2, d.1.1) = (x.1.2, x.1.1); rw [hpair]
        · cases c
          · have hpair : x.1 = (u, v) := by
              have := congrArg (fun z : GraphDart (addEdge G u v) => z.1) (Equiv.apply_symm_apply e x)
              rw [he] at this; exact this.symm
            change (v, u) = (x.1.2, x.1.1); rw [hpair]
          · have hpair : x.1 = (v, u) := by
              have := congrArg (fun z : GraphDart (addEdge G u v) => z.1) (Equiv.apply_symm_apply e x)
              rw [he] at this; exact this.symm
            change (u, v) = (x.1.2, x.1.1); rw [hpair]
      have hmap_eq : toDartMapOfSigma (addEdge G u v) M_eq.σ = M_eq := by
        have htype : ∀ (A B : DartMap (GraphDart (addEdge G u v))),
            A.α = B.α → A.σ = B.σ → A = B := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        exact htype _ _ hα_eq.symm rfl
      rw [hmap_eq]
      exact (DartMap.equivCongr_isGenusZero e M').mpr hG0 }

/-- Helper: vertex-preservation and transitivity for `M.toDartMap.insertEdge d₁ d₂`. -/
lemma insertEdge_genusZeroMap_aux {G : SimpleGraph V} (M : GenusZeroMap G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (d₁ d₂ : GraphDart G) (hd₁ : d₁.1.1 = u) (hd₂ : d₂.1.1 = v)
    (_hG0 : (M.toDartMap.insertEdge d₁ d₂ (fun h => hne (hd₁.symm.trans ((congrArg (fun x => x.1.1) h).trans hd₂)))).IsGenusZero) :
    let hd_ne : d₁ ≠ d₂ := fun h => hne (hd₁.symm.trans ((congrArg (fun x => x.1.1) h).trans hd₂))
    let M' := M.toDartMap.insertEdge d₁ d₂ hd_ne
    let e := addEdgeDartEquiv G hne hnadj
    (∀ d : GraphDart (addEdge G u v), ((M'.equivCongr e).σ d).1.1 = d.1.1) ∧
    (∀ a b : GraphDart (addEdge G u v), a.1.1 = b.1.1 → (M'.equivCongr e).σ.SameCycle a b) := by
  intro hd_ne M' e
  have hfst_sum : ∀ z : GraphDart G ⊕ Bool, (e (M'.σ z)).1.1 = (e z).1.1 := by
    rintro (x | c)
    · by_cases hx1 : x = d₁
      · rw [hx1, M.toDartMap.insertEdge_σ_p₁ d₁ d₂ hd_ne]; exact hd₁.symm
      · by_cases hx2 : x = d₂
        · rw [hx2, M.toDartMap.insertEdge_σ_p₂ d₁ d₂ hd_ne]; exact hd₂.symm
        · rw [M.toDartMap.insertEdge_σ_other d₁ d₂ hd_ne hx1 hx2]; exact M.σ_fst x
    · cases c
      · rw [M.toDartMap.insertEdge_σ_f d₁ d₂ hd_ne]; exact (M.σ_fst d₁).trans hd₁
      · rw [M.toDartMap.insertEdge_σ_t d₁ d₂ hd_ne]; exact (M.σ_fst d₂).trans hd₂
  have hfst : ∀ d : GraphDart (addEdge G u v), ((M'.equivCongr e).σ d).1.1 = d.1.1 := fun d => by
    have h1 : (M'.equivCongr e).σ d = e (M'.σ (e.symm d)) := rfl
    rw [h1, hfst_sum, Equiv.apply_symm_apply]
  have hsame_old : ∀ x y : GraphDart G, M.σ.SameCycle x y → M'.σ.SameCycle (Sum.inl x) (Sum.inl y) := by
    intro x y hxy
    obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => exact Perm.SameCycle.rfl
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      refine ih.trans ?_
      set z := (M.σ ^ m) x
      by_cases hz1 : z = d₁
      · rw [hz1]
        have h1 : M'.σ.SameCycle (Sum.inl d₁) (Sum.inr false) :=
          ⟨1, by simpa using M.toDartMap.insertEdge_σ_p₁ d₁ d₂ hd_ne⟩
        have h2 : M'.σ.SameCycle (Sum.inr false) (Sum.inl (M.σ d₁)) :=
          ⟨1, by change M'.σ (Sum.inr false) = Sum.inl (M.toDartMap.σ d₁); exact M.toDartMap.insertEdge_σ_f d₁ d₂ hd_ne⟩
        exact h1.trans h2
      · by_cases hz2 : z = d₂
        · rw [hz2]
          have h1 : M'.σ.SameCycle (Sum.inl d₂) (Sum.inr true) :=
            ⟨1, by simpa using M.toDartMap.insertEdge_σ_p₂ d₁ d₂ hd_ne⟩
          have h2 : M'.σ.SameCycle (Sum.inr true) (Sum.inl (M.σ d₂)) :=
            ⟨1, by change M'.σ (Sum.inr true) = Sum.inl (M.toDartMap.σ d₂); exact M.toDartMap.insertEdge_σ_t d₁ d₂ hd_ne⟩
          exact h1.trans h2
        · exact ⟨1, by change M'.σ (Sum.inl z) = Sum.inl (M.toDartMap.σ z); exact M.toDartMap.insertEdge_σ_other d₁ d₂ hd_ne hz1 hz2⟩
  have hsame_sum : ∀ z₁ z₂ : GraphDart G ⊕ Bool, (e z₁).1.1 = (e z₂).1.1 → M'.σ.SameCycle z₁ z₂ := by
    have h1 : M'.σ.SameCycle (Sum.inl d₁) (Sum.inr false) :=
      ⟨1, by simpa using M.toDartMap.insertEdge_σ_p₁ d₁ d₂ hd_ne⟩
    have h2 : M'.σ.SameCycle (Sum.inl d₂) (Sum.inr true) :=
      ⟨1, by simpa using M.toDartMap.insertEdge_σ_p₂ d₁ d₂ hd_ne⟩
    rintro (x | c1) (y | c2) h
    · exact hsame_old x y (M.σ_trans x y h)
    · cases c2
      · exact (hsame_old x d₁ (M.σ_trans x d₁ (h.trans hd₁.symm))).trans h1
      · exact (hsame_old x d₂ (M.σ_trans x d₂ (h.trans hd₂.symm))).trans h2
    · cases c1
      · exact h1.symm.trans (hsame_old d₁ y (M.σ_trans d₁ y (hd₁.trans h)))
      · exact h2.symm.trans (hsame_old d₂ y (M.σ_trans d₂ y (hd₂.trans h)))
    · cases c1 <;> cases c2
      · exact Perm.SameCycle.rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · exact Perm.SameCycle.rfl
  have htrans : ∀ a b : GraphDart (addEdge G u v), a.1.1 = b.1.1 → (M'.equivCongr e).σ.SameCycle a b := by
    intro a b hab
    have hs : M'.σ.SameCycle (e.symm a) (e.symm b) := by
      apply hsame_sum; simpa using hab
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    have hpow : ∀ n : ℕ, ((M'.equivCongr e).σ ^ n) a = e ((M'.σ ^ n) (e.symm a)) := by
      intro n; induction n with
      | zero => simp
      | succ m ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]; simp [DartMap.equivCongr]
    rw [hpow, hk, Equiv.apply_symm_apply]
  exact ⟨hfst, htrans⟩

/-- **Same-Face Chord Insertion on `GenusZeroMap`**: if `d₁` (at `u`) and `d₂` (at `v`) lie in the
same face of `M` (`u ≠ v`, `¬ G.Adj u v`), we can insert edge `(u, v)` preserving genus 0! -/
def GenusZeroMap.insertChord {G : SimpleGraph V} (M : GenusZeroMap G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (d₁ d₂ : GraphDart G) (hd₁ : d₁.1.1 = u) (hd₂ : d₂.1.1 = v)
    (hface : M.φ.SameCycle d₁ d₂) : GenusZeroMap (addEdge G u v) :=
  let hd_ne : d₁ ≠ d₂ := fun h => hne (hd₁.symm.trans ((congrArg (fun x => x.1.1) h).trans hd₂))
  let hG0 := (M.toDartMap.insertEdge_sameFace d₁ d₂ hd_ne hface).2.2.2.2.1 M.genus_zero
  let haux := insertEdge_genusZeroMap_aux M hne hnadj d₁ d₂ hd₁ hd₂ hG0
  genusZeroMapOfSumMap hne hnadj _ rfl hG0 haux.1 haux.2

/-- **Component-Bridging Edge Insertion on `GenusZeroMap`**: if `u` and `v` are in different
components of `G`, we can add edge `(u, v)` preserving genus 0! -/
def GenusZeroMap.insertBridge {G : SimpleGraph V} (M : GenusZeroMap G) {u v : V} (hnot : ¬ G.Reachable u v)
    (d₁ d₂ : GraphDart G) (hd₁ : d₁.1.1 = u) (hd₂ : d₂.1.1 = v) :
    GenusZeroMap (addEdge G u v) :=
  have hne : u ≠ v := fun h => hnot (h ▸ SimpleGraph.Reachable.refl u)
  have hnadj : ¬ G.Adj u v := fun h => hnot (SimpleGraph.Adj.reachable h)
  have hnot_map : ¬ M.toDartMap.MapReach d₁ d₂ := by
    rw [M.toDartMap_mapReach_iff, hd₁, hd₂]; exact hnot
  let hG0 := (M.toDartMap.insertEdge_diffComp d₁ d₂ hnot_map).2.2.2.2.1 M.genus_zero
  let haux := insertEdge_genusZeroMap_aux M hne hnadj d₁ d₂ hd₁ hd₂ hG0
  genusZeroMapOfSumMap hne hnadj _ rfl hG0 haux.1 haux.2

/-- **Leaf Insertion on `GenusZeroMap`**: attaching an isolated vertex `v` to a dart `d₁` at `u`
preserves genus 0, and puts the new dart `(v, u)` into the same face as every dart of `d₁`'s face! -/
def GenusZeroMap.insertLeaf {G : SimpleGraph V} (M : GenusZeroMap G) {u v : V} (hne : u ≠ v)
    (hiso : ∀ w : V, ¬ G.Adj v w) (d₁ : GraphDart G) (hd₁ : d₁.1.1 = u) :
    GenusZeroMap (addEdge G u v) :=
  have hnadj : ¬ G.Adj u v := fun h => hiso u ((G.adj_comm _ _).mp h)
  let M' := M.toDartMap.insertLeaf d₁
  let e := addEdgeDartEquiv G hne hnadj
  let hG0 : M'.IsGenusZero := (M.toDartMap.insertLeaf_props d₁).2.2.2.2.1 M.genus_zero
  have hfst_sum : ∀ z : GraphDart G ⊕ Bool, (e (M'.σ z)).1.1 = (e z).1.1 := by
    rintro (x | c)
    · by_cases hx : x = d₁
      · rw [hx, M.toDartMap.insertLeaf_σ_p₁ d₁]; exact hd₁.symm
      · rw [M.toDartMap.insertLeaf_σ_other d₁ hx]; exact M.σ_fst x
    · cases c
      · rw [M.toDartMap.insertLeaf_σ_f d₁]; exact (M.σ_fst d₁).trans hd₁
      · rw [M.toDartMap.insertLeaf_σ_t d₁]
  have hfst : ∀ d : GraphDart (addEdge G u v), ((M'.equivCongr e).σ d).1.1 = d.1.1 := fun d => by
    have h1 : (M'.equivCongr e).σ d = e (M'.σ (e.symm d)) := rfl
    rw [h1, hfst_sum, Equiv.apply_symm_apply]
  have hsame_old : ∀ x y : GraphDart G, M.σ.SameCycle x y → M'.σ.SameCycle (Sum.inl x) (Sum.inl y) := by
    intro x y hxy
    obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => exact Perm.SameCycle.rfl
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      refine ih.trans ?_
      set z := (M.σ ^ m) x
      by_cases hz : z = d₁
      · rw [hz]
        have h1 : M'.σ.SameCycle (Sum.inl d₁) (Sum.inr false) :=
          ⟨1, by simpa using M.toDartMap.insertLeaf_σ_p₁ d₁⟩
        have h2 : M'.σ.SameCycle (Sum.inr false) (Sum.inl (M.σ d₁)) :=
          ⟨1, by change M'.σ (Sum.inr false) = Sum.inl (M.toDartMap.σ d₁); exact M.toDartMap.insertLeaf_σ_f d₁⟩
        exact h1.trans h2
      · exact ⟨1, by change M'.σ (Sum.inl z) = Sum.inl (M.toDartMap.σ z); exact M.toDartMap.insertLeaf_σ_other d₁ hz⟩
  have hsame_sum : ∀ z₁ z₂ : GraphDart G ⊕ Bool, (e z₁).1.1 = (e z₂).1.1 → M'.σ.SameCycle z₁ z₂ := by
    have h1 : M'.σ.SameCycle (Sum.inl d₁) (Sum.inr false) :=
      ⟨1, by simpa using M.toDartMap.insertLeaf_σ_p₁ d₁⟩
    rintro (x | c1) (y | c2) h
    · exact hsame_old x y (M.σ_trans x y h)
    · cases c2
      · exact (hsame_old x d₁ (M.σ_trans x d₁ (h.trans hd₁.symm))).trans h1
      · change x.1.1 = v at h; exact (hiso x.1.2 (h ▸ x.2)).elim
    · cases c1
      · exact h1.symm.trans (hsame_old d₁ y (M.σ_trans d₁ y (hd₁.trans h)))
      · change v = y.1.1 at h; exact (hiso y.1.2 (h ▸ y.2)).elim
    · cases c1 <;> cases c2
      · exact Perm.SameCycle.rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · exact Perm.SameCycle.rfl
  have htrans : ∀ a b : GraphDart (addEdge G u v), a.1.1 = b.1.1 → (M'.equivCongr e).σ.SameCycle a b := by
    intro a b hab
    have hs : M'.σ.SameCycle (e.symm a) (e.symm b) := by apply hsame_sum; simpa using hab
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    have hpow : ∀ n : ℕ, ((M'.equivCongr e).σ ^ n) a = e ((M'.σ ^ n) (e.symm a)) := by
      intro n; induction n with
      | zero => simp
      | succ m ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]; simp [DartMap.equivCongr]
    rw [hpow, hk, Equiv.apply_symm_apply]
  genusZeroMapOfSumMap hne hnadj M' rfl hG0 hfst htrans

/-- **Key Face-Splitting Invariant for `insertChord`**:
When inserting chord `(u, v)` between `d₁` (at `u`) and `d₂` (at `v`) in the same face of `M`,
EVERY dart `x` in `orbitSet M.φ d₁` ends up in the SAME face of the new map as EITHER
the new dart `(u, v)` OR the new dart `(v, u)` — and in particular, EVERY dart in `orbitSet M.φ d₁`
shares a face with a dart whose source is `v` (specifically `(v, u)` or `d₂`!)! -/
lemma GenusZeroMap.insertChord_face_covers_v {G : SimpleGraph V} (M : GenusZeroMap G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (d₁ d₂ : GraphDart G) (hd₁ : d₁.1.1 = u) (hd₂ : d₂.1.1 = v)
    (hface : M.φ.SameCycle d₁ d₂) :
    let M₁ := M.insertChord hne hnadj d₁ d₂ hd₁ hd₂ hface
    let e := addEdgeDartEquiv G hne hnadj
    ∀ x : GraphDart G, M.φ.SameCycle d₁ x →
      ∃ dv : GraphDart (addEdge G u v), dv.1.1 = v ∧ M₁.φ.SameCycle dv (e (Sum.inl x)) := by
  intro M₁ e x hx
  -- In `M' := M.toDartMap.insertEdge d₁ d₂ hd_ne`, every `Sum.inl x` with `M.φ.SameCycle d₁ x`
  -- lies in the `M'.φ`-orbit of `Sum.inr false` (whose `M'.φ`-image is `Sum.inl d₂` at `v`!)
  -- OR in the `M'.φ`-orbit of `Sum.inr true` (which is ITSELF at `v`!).
  let hd_ne : d₁ ≠ d₂ := fun h => hne (hd₁.symm.trans ((congrArg (fun x => x.1.1) h).trans hd₂))
  let M' := M.toDartMap.insertEdge d₁ d₂ hd_ne
  have hα_f : M'.α (Sum.inr false) = Sum.inr true := M.toDartMap.insertEdge_α_f d₁ d₂ hd_ne
  have hα_t : M'.α (Sum.inr true) = Sum.inr false := by simp [M', DartMap.insertEdge]
  have hσ_p₁ : M'.σ (Sum.inl d₁) = Sum.inr false := M.toDartMap.insertEdge_σ_p₁ d₁ d₂ hd_ne
  have hσ_p₂ : M'.σ (Sum.inl d₂) = Sum.inr true := M.toDartMap.insertEdge_σ_p₂ d₁ d₂ hd_ne
  have hσ_f : M'.σ (Sum.inr false) = Sum.inl (M.σ d₁) := M.toDartMap.insertEdge_σ_f d₁ d₂ hd_ne
  have hσ_t : M'.σ (Sum.inr true) = Sum.inl (M.σ d₂) := M.toDartMap.insertEdge_σ_t d₁ d₂ hd_ne
  have hσ_inv_f : M'.σ⁻¹ (Sum.inr false) = Sum.inl d₁ := by
    apply M'.σ.injective; simpa using hσ_p₁.symm
  have hσ_inv_t : M'.σ⁻¹ (Sum.inr true) = Sum.inl d₂ := by
    apply M'.σ.injective; simpa using hσ_p₂.symm
  have hφ_f : M'.φ (Sum.inr false) = Sum.inl d₂ := by
    dsimp only [DartMap.φ]; rw [Perm.mul_apply, hα_f, hσ_inv_t]
  have hφ_t : M'.φ (Sum.inr true) = Sum.inl d₁ := by
    dsimp only [DartMap.φ]; rw [Perm.mul_apply, hα_t, hσ_inv_f]
  have hφ_old : ∀ y : GraphDart G, M'.φ (Sum.inl y) =
      if M.φ y = d₁ then Sum.inr false
      else if M.φ y = d₂ then Sum.inr true
      else Sum.inl (M.φ y) := by
    intro y
    apply M'.σ.injective
    have h1 : M'.σ (M'.φ (Sum.inl y)) = Sum.inl (dartAlpha G y) := by
      simp [DartMap.φ, M', DartMap.insertEdge, GenusZeroMap.toDartMap, toDartMapOfSigma]
    rw [h1]
    split_ifs with hy1 hy2
    · rw [hσ_f, ← hy1]; simp [GenusZeroMap.φ, GenusZeroMap.toDartMap, toDartMapOfSigma, DartMap.φ]
    · rw [hσ_t, ← hy2]; simp [GenusZeroMap.φ, GenusZeroMap.toDartMap, toDartMapOfSigma, DartMap.φ]
    · rw [M.toDartMap.insertEdge_σ_other d₁ d₂ hd_ne hy1 hy2]
      simp [GenusZeroMap.φ, GenusZeroMap.toDartMap, toDartMapOfSigma, DartMap.φ]
  -- Walk `M.φ` from `d₁` to `x`!
  have hcover : ∀ n : ℕ, M'.φ.SameCycle (Sum.inl d₂) (Sum.inl ((M.φ ^ n) d₁)) ∨
      M'.φ.SameCycle (Sum.inr true) (Sum.inl ((M.φ ^ n) d₁)) := by
    intro n
    induction n with
    | zero => exact Or.inr ⟨1, by simpa using hφ_t⟩
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      set y := (M.φ ^ m) d₁
      have hy := hφ_old y
      by_cases h1 : M.φ y = d₁
      · rw [h1]; exact Or.inr ⟨1, by simpa using hφ_t⟩
      · by_cases h2 : M.φ y = d₂
        · rw [h2]; exact Or.inl Perm.SameCycle.rfl
        · simp only [h1, h2, ↓reduceIte] at hy
          have hstep : M'.φ.SameCycle (Sum.inl y) (Sum.inl (M.φ y)) := ⟨1, by simpa using hy⟩
          rcases ih with h | h
          · exact Or.inl (h.trans hstep)
          · exact Or.inr (h.trans hstep)
  obtain ⟨k, rfl⟩ := hx.exists_nat_pow_eq
  -- Transport `M'.φ.SameCycle` to `M₁.φ.SameCycle` via `e`
  have hφ_eq : M₁.toDartMap = M'.equivCongr e := by
    have hα_eq : (M'.equivCongr e).α = dartAlpha (addEdge G u v) := by
      apply Equiv.Perm.ext; intro y
      apply Subtype.ext
      have h1 : (M'.equivCongr e).α y = e (M'.α (e.symm y)) := by
        have := (show (M'.equivCongr e).α (e (e.symm y)) = e (M'.α (e.symm y)) by simp [DartMap.equivCongr])
        simpa using this
      rw [h1]
      rcases he : e.symm y with d | c
      · have hpair : y.1 = d.1 := by
          have := congrArg (fun z : GraphDart (addEdge G u v) => z.1) (Equiv.apply_symm_apply e y)
          rw [he] at this; exact this.symm
        change (d.1.2, d.1.1) = (y.1.2, y.1.1); rw [hpair]
      · cases c
        · have hpair : y.1 = (u, v) := by
            have := congrArg (fun z : GraphDart (addEdge G u v) => z.1) (Equiv.apply_symm_apply e y)
            rw [he] at this; exact this.symm
          change (v, u) = (y.1.2, y.1.1); rw [hpair]
        · have hpair : y.1 = (v, u) := by
            have := congrArg (fun z : GraphDart (addEdge G u v) => z.1) (Equiv.apply_symm_apply e y)
            rw [he] at this; exact this.symm
          change (u, v) = (y.1.2, y.1.1); rw [hpair]
    have htype : ∀ (A B : DartMap (GraphDart (addEdge G u v))),
        A.α = B.α → A.σ = B.σ → A = B := by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
    exact htype _ _ hα_eq.symm rfl
  have hlift : ∀ z₁ z₂ : GraphDart G ⊕ Bool, M'.φ.SameCycle z₁ z₂ → M₁.φ.SameCycle (e z₁) (e z₂) := by
    intro z₁ z₂ hsc
    have h1 : M₁.φ = e.permCongr M'.φ := by
      change M₁.toDartMap.φ = _; rw [hφ_eq, DartMap.equivCongr_φ]
    rw [h1]
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    have hpow : ∀ t : ℕ, ((e.permCongr M'.φ) ^ t) (e z₁) = e ((M'.φ ^ t) z₁) := by
      intro t; induction t with
      | zero => simp
      | succ m ihm => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihm]; simp [Equiv.permCongr_apply]
    rw [hpow, hn]
  rcases hcover k with h | h
  · exact ⟨e (Sum.inl d₂), hd₂, hlift _ _ h⟩
  · exact ⟨e (Sum.inr true), rfl, hlift _ _ h⟩

/-- **Attaching an Apex Vertex `none` Inside a Face `f` to Any Subset `U` of Vertices on `f`**:
Given `M : GenusZeroMap G`, a dart `d₀ : GraphDart G`, and a subset `U : Finset V` such that
every `u ∈ U` appears as a source vertex of some dart in `orbitSet M.φ d₀`, the graph on `Option V`
obtained by lifting `G` to `some` and adding edges `(none, some u)` for all `u ∈ U` is PLANAR! -/
theorem isPlanar_attachApexToFace {G : SimpleGraph V} (M : GenusZeroMap G) (d₀ : GraphDart G) (U : Finset V)
    (hU : ∀ u ∈ U, ∃ d : GraphDart G, M.φ.SameCycle d₀ d ∧ d.1.1 = u) :
    let G_apex : SimpleGraph (Option V) :=
      { Adj := fun x y =>
          match x, y with
          | some a, some b => G.Adj a b
          | none, some u => u ∈ U
          | some u, none => u ∈ U
          | none, none => False
        symm := ⟨by
          rintro (_ | a) (_ | b) h
          · exact False.elim h
          · exact h
          · exact h
          · exact (G.adj_comm _ _).mp h⟩
        loopless := ⟨by rintro (a | _) h; exact h; exact G.ne_of_adj h rfl⟩ }
    IsPlanar G_apex := by
  classical
  -- Lift `M : GenusZeroMap G` to `G_lift` on `Option V` (where `none` is isolated)
  let G_lift : SimpleGraph (Option V) :=
    { Adj := fun x y =>
        match x, y with
        | some a, some b => G.Adj a b
        | _, _ => False
      symm := ⟨by rintro (_ | a) (_ | b) h <;> simp_all [G.adj_comm]⟩
      loopless := ⟨by rintro (_ | a) h; exact h; exact G.ne_of_adj h rfl⟩ }
  let liftEquiv : GraphDart G ≃ GraphDart G_lift :=
    { toFun := fun ⟨(a, b), hab⟩ => ⟨(some a, some b), hab⟩
      invFun := fun ⟨(x, y), hxy⟩ =>
        match x, y, hxy with
        | some a, some b, hab => ⟨(a, b), hab⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ => by cases x <;> cases y <;> first | exact False.elim hxy | rfl }
  let M₀ : GenusZeroMap G_lift :=
    { σ := liftEquiv.permCongr M.σ
      σ_fst := fun ⟨(x, y), hxy⟩ => by
        cases x <;> cases y
        · exact False.elim hxy
        · exact False.elim hxy
        · exact False.elim hxy
        · exact congrArg some (M.σ_fst _)
      σ_trans := fun d₁ d₂ h => by
        rcases d₁ with ⟨⟨x₁, y₁⟩, h₁⟩; rcases d₂ with ⟨⟨x₂, y₂⟩, h₂⟩
        cases x₁ <;> cases y₁ <;> try exact False.elim h₁
        cases x₂ <;> cases y₂ <;> try exact False.elim h₂
        let da : GraphDart G := ⟨(_, _), h₁⟩
        let db : GraphDart G := ⟨(_, _), h₂⟩
        have hs := M.σ_trans da db (Option.some.inj h)
        obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast]
        have hpow : ∀ n : ℕ, ((liftEquiv.permCongr M.σ) ^ n) (liftEquiv da) =
            liftEquiv ((M.σ ^ n) da) := by
          intro n; induction n with
          | zero => rfl
          | succ m ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]; simp [Equiv.permCongr_apply]
        exact (hpow k).trans (congrArg liftEquiv hk)
      genus_zero := by
        have heq : toDartMapOfSigma G_lift (liftEquiv.permCongr M.σ) = M.toDartMap.equivCongr liftEquiv := by
          have hα : (M.toDartMap.equivCongr liftEquiv).α = dartAlpha G_lift := by
            apply Equiv.Perm.ext; intro d; rcases d with ⟨⟨x, y⟩, hxy⟩; cases x <;> cases y <;> first | exact False.elim hxy | rfl
          have htype : ∀ (A B : DartMap (GraphDart G_lift)), A.α = B.α → A.σ = B.σ → A = B := by
            rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
          exact htype _ _ hα.symm rfl
        rw [heq]
        exact (DartMap.equivCongr_isGenusZero liftEquiv M.toDartMap).mpr M.genus_zero }
  -- Now induct on `T : Finset V` (subset of `U`), maintaining the stronger invariant:
  -- For any nonempty `T ⊆ U`, `G_T` admits a `GenusZeroMap M_T` such that for EVERY `w ∈ U \ T`,
  -- there is a dart `dw` at `some w` and a dart `dn` at `none` in the SAME `M_T.φ`-orbit!
  let graphFor (T : Finset V) : SimpleGraph (Option V) :=
    { Adj := fun x y =>
        match x, y with
        | some a, some b => G.Adj a b
        | none, some u => u ∈ T
        | some u, none => u ∈ T
        | none, none => False
      symm := ⟨by rintro (_ | a) (_ | b) h <;> simp_all [G.adj_comm]⟩
      loopless := ⟨by rintro (_ | a) h; exact h; exact G.ne_of_adj h rfl⟩ }
  -- Helper: adding `u ∉ T` to `graphFor T` is `addEdge (graphFor T) (some u) none`
  have hadd_eq : ∀ (T : Finset V) (u : V), graphFor (insert u T) = addEdge (graphFor T) (some u) none := by
    intro T u
    ext x y
    rw [addEdge_adj (by simp)]
    rcases x with _ | a <;> rcases y with _ | b <;> simp [graphFor]
    · tauto
    · tauto
  -- Prove by induction on `T : Finset V`:
  suffices ∀ T : Finset V, T ⊆ U →
      ∃ M_T : GenusZeroMap (graphFor T),
        (T.Nonempty → ∀ w ∈ U, w ∉ T →
          ∃ (dn dw : GraphDart (graphFor T)), dn.1.1 = none ∧ dw.1.1 = some w ∧ M_T.φ.SameCycle dn dw) by
    obtain ⟨M_U, _⟩ := this U (Finset.Subset.refl U)
    exact ⟨M_U⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    intro _
    have heq : graphFor ∅ = G_lift := by ext (_ | a) (_ | b) <;> simp [graphFor, G_lift]
    refine ⟨heq ▸ M₀, fun hne => by simp at hne⟩
  | @insert u T huT ih =>
    intro hsub
    have huU : u ∈ U := hsub (Finset.mem_insert_self u T)
    have hTsub : T ⊆ U := (Finset.subset_insert u T).trans hsub
    by_cases hT : T.Nonempty
    · obtain ⟨M_T, hinv⟩ := ih hTsub
      obtain ⟨dn, du, hdn, hdu, hsame⟩ := hinv hT u huU huT
      have hnadj : ¬ (graphFor T).Adj (some u) none := by simp [graphFor, huT]
      have hne : (some u : Option V) ≠ none := by simp
      let M_add := M_T.insertChord hne hnadj du dn hdu hdn hsame.symm
      rw [hadd_eq T u]
      refine ⟨M_add, fun _ w hwU hwNot => ?_⟩
      have hwT : w ∉ T := fun h => hwNot (Finset.mem_insert_of_mem h)
      obtain ⟨dn', dw', hdn', hdw', hsame'⟩ := hinv hT w hwU hwT
      -- Does `dw'` share a face with `du` in `M_T`?
      -- Wait: `dn'` and `dn` might be in DIFFERENT faces of `M_T`!
      -- If `M_T.φ.SameCycle du dw'`, use `insertChord_face_covers_v` (with `v = none`)!
      -- If `¬ M_T.φ.SameCycle du dw'`, then `dw'` and `dn'` are in a COMPLETELY UNTOUCHED face of `M_T`,
      -- so `M_add.φ` STILL keeps `dn'` and `dw'` in the SAME face!!
      by_cases hsame_du : M_T.φ.SameCycle du dw'
      · obtain ⟨d_none, hd_none, hsc⟩ :=
          M_T.insertChord_face_covers_v hne hnadj du dn hdu hdn hsame.symm dw' hsame_du
        exact ⟨d_none, addEdgeDartEquiv (graphFor T) hne hnadj (Sum.inl dw'), hd_none, hdw', hsc⟩
      · -- Untouched face: `M_T.φ` on `orbitSet M_T.φ dn'` never hits `du` or `dn`, so `M_add.φ` acts identically!
        have hkeep : ∀ (a b : GraphDart (graphFor T)),
            M_T.φ.SameCycle a b → ¬ M_T.φ.SameCycle du a →
            M_add.φ.SameCycle (addEdgeDartEquiv (graphFor T) hne hnadj (Sum.inl a))
              (addEdgeDartEquiv (graphFor T) hne hnadj (Sum.inl b)) := by
          intro a b hab hnot_du
          let e := addEdgeDartEquiv (graphFor T) hne hnadj
          let hd_ne : du ≠ dn := fun h => hne (hdu.symm.trans ((congrArg (fun x => x.1.1) h).trans hdn))
          let M' := M_T.toDartMap.insertEdge du dn hd_ne
          have hφ_eq : M_add.φ = e.permCongr M'.φ := by
            have hα_eq : (M'.equivCongr e).α = dartAlpha (addEdge (graphFor T) (some u) none) := by
              apply Equiv.Perm.ext; intro y; apply Subtype.ext
              have h1 : (M'.equivCongr e).α y = e (M'.α (e.symm y)) := by
                have := (show (M'.equivCongr e).α (e (e.symm y)) = e (M'.α (e.symm y)) by simp [DartMap.equivCongr])
                simpa using this
              rw [h1]
              rcases he : e.symm y with d | c
              · have hp : y.1 = d.1 := by
                  have := congrArg (fun z : GraphDart (addEdge (graphFor T) (some u) none) => z.1)
                    (Equiv.apply_symm_apply e y)
                  rw [he] at this; exact this.symm
                change (d.1.2, d.1.1) = (y.1.2, y.1.1); rw [hp]
              · cases c
                · have hp : y.1 = (some u, none) := by
                    have := congrArg (fun z : GraphDart (addEdge (graphFor T) (some u) none) => z.1)
                      (Equiv.apply_symm_apply e y)
                    rw [he] at this; exact this.symm
                  change (none, some u) = (y.1.2, y.1.1); rw [hp]
                · have hp : y.1 = (none, some u) := by
                    have := congrArg (fun z : GraphDart (addEdge (graphFor T) (some u) none) => z.1)
                      (Equiv.apply_symm_apply e y)
                    rw [he] at this; exact this.symm
                  change (some u, none) = (y.1.2, y.1.1); rw [hp]
            have htype : ∀ (A B : DartMap (GraphDart (addEdge (graphFor T) (some u) none))),
                A.α = B.α → A.σ = B.σ → A = B := by
              rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
            have hmap : M_add.toDartMap = M'.equivCongr e := htype _ _ hα_eq.symm rfl
            change M_add.toDartMap.φ = _; rw [hmap, DartMap.equivCongr_φ]
          have hφ_step : ∀ y : GraphDart (graphFor T), ¬ M_T.φ.SameCycle du y →
              M'.φ (Sum.inl y) = Sum.inl (M_T.φ y) := by
            intro y hy
            apply M'.σ.injective
            have h1 : M'.σ (M'.φ (Sum.inl y)) = Sum.inl (dartAlpha (graphFor T) y) := by
              simp [DartMap.φ, M', DartMap.insertEdge, GenusZeroMap.toDartMap, toDartMapOfSigma]
            rw [h1]
            have hne1 : M_T.φ y ≠ du := fun h => hy (by rw [← h]; exact Perm.SameCycle.symm ⟨1, rfl⟩)
            have hne2 : M_T.φ y ≠ dn := fun h => hy (hsame.symm.trans (by rw [← h]; exact Perm.SameCycle.symm ⟨1, rfl⟩))
            rw [M_T.toDartMap.insertEdge_σ_other du dn hd_ne hne1 hne2]
            simp [GenusZeroMap.φ, GenusZeroMap.toDartMap, toDartMapOfSigma, DartMap.φ]
          obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
          have hsc_M' : M'.φ.SameCycle (Sum.inl a) (Sum.inl ((M_T.φ ^ k) a)) := by
            refine ⟨(k : ℤ), ?_⟩
            rw [zpow_natCast]
            clear hab
            induction k with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihm]
              apply hφ_step
              intro hdu_m
              exact hnot_du (hdu_m.trans (Perm.SameCycle.symm ⟨(m : ℤ), by rw [zpow_natCast]⟩))
          rw [hφ_eq]
          obtain ⟨m, hm⟩ := hsc_M'.exists_nat_pow_eq
          refine ⟨(m : ℤ), ?_⟩
          rw [zpow_natCast]
          have hpow : ∀ t : ℕ, ((e.permCongr M'.φ) ^ t) (e (Sum.inl a)) = e ((M'.φ ^ t) (Sum.inl a)) := by
            intro t; induction t with
            | zero => simp
            | succ r ihr => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihr]; simp [Equiv.permCongr_apply]
          rw [hpow, hm]
        have hnot_dn' : ¬ M_T.φ.SameCycle du dn' := fun h => hsame_du (h.trans hsame')
        have hsc := hkeep dn' dw' hsame' hnot_dn'
        exact ⟨addEdgeDartEquiv (graphFor T) hne hnadj (Sum.inl dn'),
               addEdgeDartEquiv (graphFor T) hne hnadj (Sum.inl dw'), hdn', hdw', hsc⟩
    · -- Base case `T = ∅`: attach `none` to `some u` using `M₀.insertLeaf`!
      rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      obtain ⟨du, hdu_sc, hdu_fst⟩ := hU u huU
      have hne : (some u : Option V) ≠ none := by simp
      have hiso : ∀ w : Option V, ¬ G_lift.Adj none w := fun _ h => h
      let du_lift : GraphDart G_lift := liftEquiv du
      have hdu_lift_fst : du_lift.1.1 = some u := congrArg some hdu_fst
      let M₁ := M₀.insertLeaf hne hiso du_lift hdu_lift_fst
      have heq_G : graphFor (insert u ∅) = addEdge G_lift (some u) none := by
        ext (_ | a) (_ | b) <;> simp [addEdge_adj hne, G_lift, graphFor]
      rw [heq_G]
      refine ⟨M₁, fun _ w hwU _ => ?_⟩
      obtain ⟨dw, hdw_sc, hdw_fst⟩ := hU w hwU
      have hsc_G : M.φ.SameCycle du dw := hdu_sc.symm.trans hdw_sc
      -- Transport `hsc_G` to `M₀.φ`, then use `DartMap.insertLeaf_props`!
      have hsc_M₀ : M₀.φ.SameCycle du_lift (liftEquiv dw) := by
        have hφ0 : M₀.φ = liftEquiv.permCongr M.φ := by
          have hα : (M.toDartMap.equivCongr liftEquiv).α = dartAlpha G_lift := by
            apply Equiv.Perm.ext; intro d; rcases d with ⟨⟨x, y⟩, hxy⟩; cases x <;> cases y <;> first | exact False.elim hxy | rfl
          have htype : ∀ (A B : DartMap (GraphDart G_lift)), A.α = B.α → A.σ = B.σ → A = B := by
            rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
          have hmap : M₀.toDartMap = M.toDartMap.equivCongr liftEquiv := htype _ _ hα.symm rfl
          change M₀.toDartMap.φ = _; rw [hmap, DartMap.equivCongr_φ]; rfl
        rw [hφ0]
        obtain ⟨k, hk⟩ := hsc_G.exists_nat_pow_eq
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast]
        have hpow : ∀ n : ℕ, ((liftEquiv.permCongr M.φ) ^ n) (liftEquiv du) = liftEquiv ((M.φ ^ n) du) := by
          intro n; induction n with
          | zero => simp
          | succ m ihm => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihm]; simp [Equiv.permCongr_apply]
        rw [hpow, hk]
      have hleaf := (M₀.toDartMap.insertLeaf_props du_lift).2.2.2.2.2.2.2 (liftEquiv dw) hsc_M₀
      have hnadj : ¬ G_lift.Adj (some u) none := fun h => h
      let e := addEdgeDartEquiv G_lift hne hnadj
      have hφ1 : M₁.φ = e.permCongr (M₀.toDartMap.insertLeaf du_lift).φ := by
        have hα : ((M₀.toDartMap.insertLeaf du_lift).equivCongr e).α = dartAlpha (addEdge G_lift (some u) none) := by
          apply Equiv.Perm.ext; intro y; apply Subtype.ext
          have h1 : ((M₀.toDartMap.insertLeaf du_lift).equivCongr e).α y =
              e ((M₀.toDartMap.insertLeaf du_lift).α (e.symm y)) := by
            have := (show ((M₀.toDartMap.insertLeaf du_lift).equivCongr e).α (e (e.symm y)) =
                e ((M₀.toDartMap.insertLeaf du_lift).α (e.symm y)) by simp [DartMap.equivCongr])
            simpa using this
          rw [h1]
          rcases he : e.symm y with d | c
          · have hp : y.1 = d.1 := by
              have := congrArg (fun z : GraphDart (addEdge G_lift (some u) none) => z.1)
                (Equiv.apply_symm_apply e y)
              rw [he] at this; exact this.symm
            change (d.1.2, d.1.1) = (y.1.2, y.1.1); rw [hp]
          · cases c
            · have hp : y.1 = (some u, none) := by
                have := congrArg (fun z : GraphDart (addEdge G_lift (some u) none) => z.1)
                  (Equiv.apply_symm_apply e y)
                rw [he] at this; exact this.symm
              change (none, some u) = (y.1.2, y.1.1); rw [hp]
            · have hp : y.1 = (none, some u) := by
                have := congrArg (fun z : GraphDart (addEdge G_lift (some u) none) => z.1)
                  (Equiv.apply_symm_apply e y)
                rw [he] at this; exact this.symm
              change (some u, none) = (y.1.2, y.1.1); rw [hp]
        have htype : ∀ (A B : DartMap (GraphDart (addEdge G_lift (some u) none))),
            A.α = B.α → A.σ = B.σ → A = B := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        have hmap : M₁.toDartMap = (M₀.toDartMap.insertLeaf du_lift).equivCongr e := htype _ _ hα.symm rfl
        change M₁.toDartMap.φ = _; rw [hmap, DartMap.equivCongr_φ]
      have hsc_M₁ : M₁.φ.SameCycle (e (Sum.inr true)) (e (Sum.inl (liftEquiv dw))) := by
        rw [hφ1]
        obtain ⟨k, hk⟩ := hleaf.exists_nat_pow_eq
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast]
        have hpow : ∀ n : ℕ, ((e.permCongr (M₀.toDartMap.insertLeaf du_lift).φ) ^ n) (e (Sum.inr true)) =
            e (((M₀.toDartMap.insertLeaf du_lift).φ ^ n) (Sum.inr true)) := by
          intro n; induction n with
          | zero => simp
          | succ m ihm => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihm]; simp [Equiv.permCongr_apply]
        rw [hpow, hk]
      exact ⟨e (Sum.inr true), e (Sum.inl (liftEquiv dw)), rfl, congrArg some hdw_fst, hsc_M₁⟩

end GraphInsert

/-! ### Triangulating Any Finite Simple Planar Graph (`|V| ≥ 3`) -/
section Triangulate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every single-edge graph is planar (`|V| = 2, |E| = 1, |F| = 1, C = 1`, `χ = 2`). -/
lemma isPlanar_single_edge (u v : V) (hne : u ≠ v) :
    IsPlanar (SimpleGraph.fromEdgeSet {s(u, v)}) := by
  let G := SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  have hG : ∀ a b, G.Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := fun a b => by
    simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
  let duv : GraphDart G := ⟨(u, v), (hG u v).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  let dvu : GraphDart G := ⟨(v, u), (hG v u).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have hd_all : ∀ d : GraphDart G, d = duv ∨ d = dvu := fun ⟨⟨a, b⟩, hab⟩ => by
    rcases (hG a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨{
    σ := 1
    σ_fst := fun _ => rfl
    σ_trans := fun d₁ d₂ h => by
      rcases hd_all d₁ with rfl | rfl <;> rcases hd_all d₂ with rfl | rfl
      · exact Perm.SameCycle.rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · exact Perm.SameCycle.rfl
    genus_zero := by
      classical
      let M := toDartMapOfSigma G 1
      have hne_d : duv ≠ dvu := fun h => hne (congrArg (fun z : GraphDart G => z.1.1) h)
      have huniv : (Finset.univ : Finset (GraphDart G)) = {duv, dvu} := by
        ext d; simp [hd_all d]
      have hcard : Fintype.card (GraphDart G) = 2 := by
        rw [← Finset.card_univ, huniv, Finset.card_pair hne_d]
      have hE : M.numEdges = 1 := by
        have := two_mul_numOrbits_involution M.α_inv M.α_no_fix
        change 2 * M.numEdges = Fintype.card (GraphDart G) at this
        omega
      have hV : M.numVerts = 2 := by
        have horb : ∀ d : GraphDart G, orbitSet (1 : Perm (GraphDart G)) d = {d} := fun d => by
          ext x; simp [mem_orbitSet, Perm.SameCycle, eq_comm]
        have hinj : Function.Injective (orbitSet (1 : Perm (GraphDart G))) := fun a b h => by
          rw [horb, horb] at h; exact Finset.singleton_injective h
        change (Finset.univ.image (orbitSet (1 : Perm (GraphDart G)))).card = 2
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
      have hF : M.numFaces = 1 := by
        have : Nonempty (GraphDart G) := ⟨duv⟩
        apply numOrbits_eq_one_of_transitive
        intro a b
        have hφ_eq : M.φ = dartAlpha G := by ext x; simp [M, DartMap.φ, toDartMapOfSigma]
        rw [hφ_eq]
        rcases hd_all a with rfl | rfl <;> rcases hd_all b with rfl | rfl
        · exact Perm.SameCycle.rfl
        · exact ⟨1, rfl⟩
        · exact ⟨1, rfl⟩
        · exact Perm.SameCycle.rfl
      have hC : M.numComps = 1 := by
        have : Nonempty (GraphDart G) := ⟨duv⟩
        apply DartMap.numComps_eq_one_of_connected
        intro a b
        rcases hd_all a with rfl | rfl <;> rcases hd_all b with rfl | rfl
        · exact M.mapReach_refl _
        · exact M.mapReach_α duv
        · exact M.mapReach_α dvu
        · exact M.mapReach_refl _
      change M.IsGenusZero
      unfold DartMap.IsGenusZero DartMap.eulerChar
      omega }⟩

/-- **Planar Triangulation Augmentation**:
Every finite simple planar graph `G` on `|V| ≥ 3` vertices is a subgraph of a connected simple
planar graph `T` admitting a `GenusZeroMap M` in which EVERY face is a triangle (`(M.φ ^ 3) d = d`). -/
theorem triangulateGenusZeroMap {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hG : IsPlanar G) :
    ∃ (T : SimpleGraph V) (M : GenusZeroMap T),
      G ≤ T ∧ T.Connected ∧ (∀ d : GraphDart T, (orbitSet M.φ d).card = 3) := by
  classical
  -- Strong induction on `(Fintype.card V)^2 - G.edgeFinset.card`
  have hmax : ∀ H : SimpleGraph V, H.edgeFinset.card ≤ (Fintype.card V) ^ 2 := fun H => by
    have h1 : H.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
    have h2 : Fintype.card (Sym2 V) = (Fintype.card V + 1).choose 2 := Sym2.card
    rw [Nat.choose_two_right, Nat.add_sub_cancel] at h2
    have h3 : (Fintype.card V + 1) * Fintype.card V / 2 ≤ (Fintype.card V) ^ 2 := by
      have hsq : (Fintype.card V + 1) * Fintype.card V ≤ 2 * (Fintype.card V) ^ 2 := by
        cases hc : Fintype.card V with
        | zero => simp
        | succ m => nlinarith
      exact Nat.div_le_of_le_mul hsq
    omega
  suffices ∀ (k : ℕ) (H : SimpleGraph V),
      (Fintype.card V) ^ 2 - H.edgeFinset.card = k → IsPlanar H →
      ∃ (T : SimpleGraph V) (M : GenusZeroMap T),
        H ≤ T ∧ T.Connected ∧ (∀ d : GraphDart T, (orbitSet M.φ d).card = 3) by
    exact this _ G rfl hG
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hk ⟨M⟩
    -- Step 1: If `H` has an isolated vertex, add an edge incident to it!
    by_cases hiso : ∃ v : V, ∀ w : V, ¬ H.Adj v w
    · rcases hiso with ⟨v, hv⟩
      by_cases hedge : ∃ d : GraphDart H, True
      · rcases hedge with ⟨d, _⟩
        have hne : d.1.1 ≠ v := fun h => hv d.1.2 (h ▸ d.2)
        have hnadj : ¬ H.Adj d.1.1 v := fun h => hv d.1.1 ((H.adj_comm _ _).mp h)
        let H' := addEdge H d.1.1 v
        let M' := M.insertLeaf hne hv d rfl
        have hlt : (Fintype.card V) ^ 2 - H'.edgeFinset.card < k := by
          have hadd : H'.edgeFinset.card = H.edgeFinset.card + 1 := addEdge_card_edges (G := H) hne hnadj
          have hm := hmax H'
          omega
        obtain ⟨T, MT, hle', hconn', htri'⟩ := ih _ hlt H' rfl ⟨M'⟩
        exact ⟨T, MT, (le_addEdge H _ _).trans hle', hconn', htri'⟩
      · -- `H` has NO edges at all (`H = ⊥`); pick any `u ≠ v` and add edge `(u, v)`!
        have hex_u : ∃ u : V, u ≠ v := by
          by_contra hall; push Not at hall
          have : Fintype.card V ≤ 1 := by
            have hsub : (Finset.univ : Finset V) ⊆ {v} := fun x _ => by simp [hall x]
            exact (Finset.card_le_card hsub).trans (by simp)
          omega
        rcases hex_u with ⟨u, huv⟩
        have hHbot : H = ⊥ := by
          ext a b; simp only [SimpleGraph.bot_adj, iff_false]
          intro hab; exact hedge ⟨⟨(a, b), hab⟩, trivial⟩
        let H' := SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
        have hleH : H ≤ H' := by rw [hHbot]; exact bot_le
        have hlt : (Fintype.card V) ^ 2 - H'.edgeFinset.card < k := by
          have h0 : H.edgeFinset.card = 0 := by rw [hHbot]; simp
          have h1 : H'.edgeFinset.card = 1 := by
            have heq : H'.edgeFinset = {s(u, v)} := by
              ext e; induction e using Sym2.ind with
              | _ a b =>
                simp only [H', SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
                constructor
                · exact fun h => h.1
                · intro h; refine ⟨h, ?_⟩
                  intro hab; change a = b at hab; subst hab
                  have : s(u, v) = s(a, a) := h.symm
                  rw [Sym2.eq_iff] at this
                  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
            rw [heq]; simp
          have hsq : 1 ≤ (Fintype.card V) ^ 2 := by nlinarith
          omega
        obtain ⟨T, MT, hle', hconn', htri'⟩ := ih ((Fintype.card V) ^ 2 - H'.edgeFinset.card) hlt H' (by convert rfl) (isPlanar_single_edge u v huv)
        exact ⟨T, MT, hleH.trans hle', hconn', htri'⟩
    · -- No isolated vertices!
      push Not at hiso
      -- Step 2: If `H` is not connected, bridge two components!
      by_cases hconn : H.Connected
      · -- Step 3: `H` is connected and `|V| ≥ 3`, so every face has `card ≥ 3`.
        -- Check if every face has `card = 3`.
        by_cases hall3 : ∀ d : GraphDart H, (orbitSet M.φ d).card = 3
        · exact ⟨H, M, le_rfl, hconn, hall3⟩
        · push Not at hall3
          obtain ⟨d₀, hd₀_ne3⟩ := hall3
          have hge3 := M.face_card_ge_three_of_connected hconn hcard d₀
          have hge4 : 4 ≤ (orbitSet M.φ d₀).card := by omega
          -- Let `U` be the vertices on face `f = orbitSet M.φ d₀`.
          let f := orbitSet M.φ d₀
          let U := f.image (fun d : GraphDart H => d.1.1)
          -- Claim: `U` is NOT a clique in `H`, i.e., `∃ d₁ ∈ f, ∃ d₂ ∈ f, d₁.1.1 ≠ d₂.1.1 ∧ ¬ H.Adj d₁.1.1 d₂.1.1`
          have hnon_adj : ∃ d₁ ∈ f, ∃ d₂ ∈ f, d₁.1.1 ≠ d₂.1.1 ∧ ¬ H.Adj d₁.1.1 d₂.1.1 := by
            by_contra hclique
            push Not at hclique
            have hU_clique : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → H.Adj u v := by
              intro u hu v hv huv
              rcases Finset.mem_image.mp hu with ⟨d₁, hd₁, rfl⟩
              rcases Finset.mem_image.mp hv with ⟨d₂, hd₂, rfl⟩
              exact hclique d₁ hd₁ d₂ hd₂ huv
            by_cases hU4 : 4 ≤ U.card
            · -- `|U| ≥ 4`: attach apex `none` to 4 vertices of `U` → `K_5` → contradicts `not_isPlanar_K5`!
              obtain ⟨S4, hS4_sub, hS4_card⟩ := Finset.exists_subset_card_eq hU4
              have hS4_on : ∀ u ∈ S4, ∃ d : GraphDart H, M.φ.SameCycle d₀ d ∧ d.1.1 = u := by
                intro u hu
                rcases Finset.mem_image.mp (hS4_sub hu) with ⟨d, hd, rfl⟩
                exact ⟨d, mem_orbitSet.mp hd, rfl⟩
              have hplan := isPlanar_attachApexToFace M d₀ S4 hS4_on
              let K5set : Finset (Option V) := insert none (S4.image some)
              have hK5_card : K5set.card = 5 := by
                rw [Finset.card_insert_of_notMem (by simp),
                    Finset.card_image_of_injective _ (Option.some_injective V), hS4_card]
              apply not_isPlanar_K5 (S := K5set) hK5_card _ hplan
              intro x hx y hy hxy
              simp only [K5set, Finset.mem_insert, Finset.mem_image] at hx hy
              rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
              · exact (hxy rfl).elim
              · exact hb
              · exact ha
              · exact hU_clique a (hS4_sub ha) b (hS4_sub hb) (fun h => hxy (congrArg some h))
            · -- `|U| ≤ 3`: every dart `d ∈ f` has both endpoints in `U`!
              have hdart_in_U : ∀ d ∈ f, d.1.1 ∈ U ∧ d.1.2 ∈ U := by
                intro d hd
                refine ⟨Finset.mem_image_of_mem _ hd, ?_⟩
                have hφd : M.φ d ∈ f := mem_orbitSet.mpr ((mem_orbitSet.mp hd).trans ⟨1, rfl⟩)
                exact (M.φ_fst d) ▸ Finset.mem_image_of_mem _ hφd
              by_cases hU3 : U.card = 3
              · -- `|U| = 3`: `f` has `≥ 4` darts on 3 undirected edges of `U`, so by pigeonhole
                -- some edge `{d, α d}` has BOTH `d ∈ f` and `α d ∈ f`!
                let toSym2 : GraphDart H → Sym2 V := fun d => s(d.1.1, d.1.2)
                have himg_sub : f.image toSym2 ⊆ U.offDiag.image (fun p => s(p.1, p.2)) := by
                  intro e he
                  rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
                  refine Finset.mem_image.mpr ⟨(d.1.1, d.1.2), ?_, rfl⟩
                  exact Finset.mem_offDiag.mpr ⟨(hdart_in_U d hd).1, (hdart_in_U d hd).2, H.ne_of_adj d.2⟩
                -- Actually `|f.image toSym2| ≤ 3` because `U` has only 3 unordered pairs!
                have hcard_img : (f.image toSym2).card ≤ 3 := by
                  obtain ⟨a, b, c, hab, hac, hbc, hU_eq⟩ := Finset.card_eq_three.mp hU3
                  have hsub3 : f.image toSym2 ⊆ {s(a, b), s(a, c), s(b, c)} := by
                    intro e he
                    rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
                    have h1 := (hdart_in_U d hd).1
                    have h2 := (hdart_in_U d hd).2
                    rw [hU_eq] at h1 h2
                    have hne_d : d.1.1 ≠ d.1.2 := H.ne_of_adj d.2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
                    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
                    · exact (hne_d (h1.trans h2.symm)).elim
                    · simp [toSym2, h1, h2]
                    · simp [toSym2, h1, h2]
                    · simp [toSym2, h1, h2, Sym2.eq_swap]
                    · exact (hne_d (h1.trans h2.symm)).elim
                    · simp [toSym2, h1, h2]
                    · simp [toSym2, h1, h2, Sym2.eq_swap]
                    · simp [toSym2, h1, h2, Sym2.eq_swap]
                    · exact (hne_d (h1.trans h2.symm)).elim
                  exact (Finset.card_le_card hsub3).trans (by
                    calc ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).card
                      _ ≤ ({s(a, c), s(b, c)} : Finset (Sym2 V)).card + 1 := Finset.card_insert_le _ _
                      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
                      _ = 3 := rfl)
                have hnot_inj : ¬ Set.InjOn toSym2 (f : Set (GraphDart H)) := by
                  intro hinj
                  have hcard_eq := Finset.card_image_of_injOn hinj
                  have hf4 : 4 ≤ f.card := hge4
                  omega
                simp only [Set.InjOn, not_forall] at hnot_inj
                obtain ⟨d₁, hd₁, d₂, hd₂, heq_e, hne_d⟩ := hnot_inj
                have hd₂_eq : d₂ = dartAlpha H d₁ := by
                  have hsym := Sym2.eq_iff.mp heq_e
                  rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact (hne_d (Subtype.ext (Prod.ext h1 h2))).elim
                  · exact Subtype.ext (Prod.ext h2.symm h1.symm)
                -- So `d₁` and `dartAlpha H d₁` are BOTH in `f` (`M.φ.SameCycle d₁ (dartAlpha H d₁)`)!
                have hsame_φ : M.toDartMap.φ.SameCycle d₁ (M.toDartMap.α d₁) := by
                  have h1 : M.φ.SameCycle d₀ d₁ := mem_orbitSet.mp hd₁
                  have h2 : M.φ.SameCycle d₀ (dartAlpha H d₁) := hd₂_eq ▸ mem_orbitSet.mp hd₂
                  exact h1.symm.trans h2
                -- Pick the third vertex `c ∈ U \ {d₁.1.1, d₁.1.2}`!
                have hthird : ∃ c ∈ U, c ≠ d₁.1.1 ∧ c ≠ d₁.1.2 := by
                  have hsub : {d₁.1.1, d₁.1.2} ⊆ U := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl; exact (hdart_in_U d₁ hd₁).1; exact (hdart_in_U d₁ hd₁).2
                  have hpos : 0 < (U \ {d₁.1.1, d₁.1.2}).card := by
                    rw [Finset.card_sdiff_of_subset hsub, hU3, Finset.card_pair (H.ne_of_adj d₁.2)]
                    omega
                  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
                  rcases Finset.mem_sdiff.mp hc with ⟨hcU, hcNot⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcNot
                  exact ⟨c, hcU, hcNot.1, hcNot.2⟩
                rcases hthird with ⟨c, hcU, hc1, hc2⟩
                have hac : H.Adj d₁.1.1 c := hU_clique d₁.1.1 (hdart_in_U d₁ hd₁).1 c hcU hc1.symm
                have hbc : H.Adj d₁.1.2 c := hU_clique d₁.1.2 (hdart_in_U d₁ hd₁).2 c hcU hc2.symm
                -- Both `d₁.1.1` and `d₁.1.2` have degree ≥ 2 (adjacent to `c`), so `p₁ = σ⁻¹ d₁` and `p₂ = σ⁻¹ (α d₁)` lie in `D'`!
                have hσ_ne1 : M.σ⁻¹ d₁ ≠ d₁ := by
                  intro hfix
                  have hfix' : M.σ d₁ = d₁ := by simpa using (congrArg (⇑M.σ) hfix).symm
                  have hs := M.σ_trans d₁ ⟨(d₁.1.1, c), hac⟩ rfl
                  obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
                  have hpow : ∀ j : ℕ, (M.σ ^ j) d₁ = d₁ := by
                    intro j; induction j with | zero => simp | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hfix']
                  have heq : d₁ = ⟨(d₁.1.1, c), hac⟩ := (hpow k).symm.trans hk
                  exact hc2 (congrArg (fun z : GraphDart H => z.1.2) heq).symm
                have hσ_ne2 : M.σ⁻¹ (dartAlpha H d₁) ≠ dartAlpha H d₁ := by
                  intro hfix
                  have hfix' : M.σ (dartAlpha H d₁) = dartAlpha H d₁ := by simpa using (congrArg (⇑M.σ) hfix).symm
                  have hs := M.σ_trans (dartAlpha H d₁) ⟨(d₁.1.2, c), hbc⟩ rfl
                  obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
                  have hpow : ∀ j : ℕ, (M.σ ^ j) (dartAlpha H d₁) = dartAlpha H d₁ := by
                    intro j; induction j with | zero => simp | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hfix']
                  have heq : dartAlpha H d₁ = ⟨(d₁.1.2, c), hbc⟩ := (hpow k).symm.trans hk
                  exact hc1 (congrArg (fun z : GraphDart H => z.1.2) heq).symm
                have hp1 : M.toDartMap.σ⁻¹ d₁ ≠ d₁ ∧ M.toDartMap.σ⁻¹ d₁ ≠ M.toDartMap.α d₁ :=
                  ⟨hσ_ne1, fun h => H.ne_of_adj d₁.2 ((M.σ_inv_fst d₁).symm.trans (congrArg (fun z : GraphDart H => z.1.1) h))⟩
                have hp2 : M.toDartMap.σ⁻¹ (M.toDartMap.α d₁) ≠ d₁ ∧ M.toDartMap.σ⁻¹ (M.toDartMap.α d₁) ≠ M.toDartMap.α d₁ :=
                  ⟨fun h => H.ne_of_adj d₁.2 ((congrArg (fun z : GraphDart H => z.1.1) h).symm.trans (M.σ_inv_fst (dartAlpha H d₁))), hσ_ne2⟩
                -- Bridge–Face Duality says deleting `{d₁, α d₁}` disconnects `p₁` and `p₂`!
                have hsep := (M.genus_zero.sameCycle_φ_iff_separates d₁ hp1 hp2).mp hsame_φ
                -- BUT in `M.deleteEdge d₁`, `p₁` reaches `(d₁.1.1, c)` reaches `(c, d₁.1.1)` reaches `(c, d₁.1.2)` reaches `(d₁.1.2, c)` reaches `p₂`!
                let dac : GraphDart H := ⟨(d₁.1.1, c), hac⟩
                let dca : GraphDart H := ⟨(c, d₁.1.1), (H.adj_comm _ _).mp hac⟩
                let dcb : GraphDart H := ⟨(c, d₁.1.2), (H.adj_comm _ _).mp hbc⟩
                let dbc : GraphDart H := ⟨(d₁.1.2, c), hbc⟩
                have hdac : dac ≠ d₁ ∧ dac ≠ M.toDartMap.α d₁ :=
                  ⟨fun h => hc2 (congrArg (fun z : GraphDart H => z.1.2) h),
                   fun h => H.ne_of_adj d₁.2 (congrArg (fun z : GraphDart H => z.1.1) h)⟩
                have hdca : dca ≠ d₁ ∧ dca ≠ M.toDartMap.α d₁ :=
                  ⟨fun h => hc1 (congrArg (fun z : GraphDart H => z.1.1) h),
                   fun h => hc2 (congrArg (fun z : GraphDart H => z.1.1) h)⟩
                have hdcb : dcb ≠ d₁ ∧ dcb ≠ M.toDartMap.α d₁ :=
                  ⟨fun h => hc1 (congrArg (fun z : GraphDart H => z.1.1) h),
                   fun h => hc2 (congrArg (fun z : GraphDart H => z.1.1) h)⟩
                have hdbc : dbc ≠ d₁ ∧ dbc ≠ M.toDartMap.α d₁ :=
                  ⟨fun h => H.ne_of_adj d₁.2 (congrArg (fun z : GraphDart H => z.1.1) h).symm,
                   fun h => hc1 (congrArg (fun z : GraphDart H => z.1.2) h)⟩
                have hdel_σ : ∀ (x y : { z : GraphDart H // z ≠ d₁ ∧ z ≠ M.toDartMap.α d₁ }),
                    x.1.1.1 = y.1.1.1 → (M.toDartMap.deleteEdge d₁).MapReach x y := fun x y hxy => by
                  have hs0 : M.toDartMap.σ.SameCycle x.1 y.1 := M.σ_trans x.1 y.1 hxy
                  have hs1 := sameCycle_swap_excise x.2.1 y.2.1 hs0
                  have hs2 : (M.toDartMap.deleteEdgeSigmaExt d₁).SameCycle x.1 y.1 :=
                    sameCycle_swap_excise x.2.2 y.2.2 hs1
                  exact (M.toDartMap.deleteEdge d₁).mapReach_of_sameCycle_σ (by dsimp only [DartMap.deleteEdge]; exact Perm.sameCycle_subtypePerm.mpr hs2)
                have h1 : (M.toDartMap.deleteEdge d₁).MapReach ⟨M.toDartMap.σ⁻¹ d₁, hp1⟩ ⟨dac, hdac⟩ :=
                  hdel_σ _ _ (M.σ_inv_fst d₁)
                have h2 : (M.toDartMap.deleteEdge d₁).MapReach ⟨dac, hdac⟩ ⟨dca, hdca⟩ :=
                  M.toDartMap.deleteEdge_mapReach_step d₁ (Or.inl rfl)
                have h3 : (M.toDartMap.deleteEdge d₁).MapReach ⟨dca, hdca⟩ ⟨dcb, hdcb⟩ :=
                  hdel_σ _ _ rfl
                have h4 : (M.toDartMap.deleteEdge d₁).MapReach ⟨dcb, hdcb⟩ ⟨dbc, hdbc⟩ :=
                  M.toDartMap.deleteEdge_mapReach_step d₁ (Or.inl rfl)
                have h5 : (M.toDartMap.deleteEdge d₁).MapReach ⟨dbc, hdbc⟩ ⟨M.toDartMap.σ⁻¹ (M.toDartMap.α d₁), hp2⟩ :=
                  hdel_σ _ _ (M.σ_inv_fst (dartAlpha H d₁)).symm
                exact hsep ((M.toDartMap.deleteEdge d₁).mapReach_trans h1
                  ((M.toDartMap.deleteEdge d₁).mapReach_trans h2
                    ((M.toDartMap.deleteEdge d₁).mapReach_trans h3
                      ((M.toDartMap.deleteEdge d₁).mapReach_trans h4 h5))))
              · -- `|U| ≤ 2`: at most `|U| * |U| ≤ 4` pairs, in fact at most `2` off-diagonal pairs `(u, v)`!
                have hUle2 : U.card ≤ 2 := by omega
                have hsub_prod : f.image Subtype.val ⊆ U.offDiag := by
                  intro p hp
                  rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
                  exact Finset.mem_offDiag.mpr ⟨(hdart_in_U d hd).1, (hdart_in_U d hd).2, H.ne_of_adj d.2⟩
                have hcard_f : f.card ≤ U.offDiag.card := by
                  rw [← Finset.card_image_of_injective f Subtype.val_injective]
                  exact Finset.card_le_card hsub_prod
                have hoff : U.offDiag.card = U.card * U.card - U.card := Finset.offDiag_card U
                have hle2 : U.card * U.card - U.card ≤ 2 := by
                  have hc : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
                  rcases hc with h | h | h <;> simp [h]
                have hf4 : 4 ≤ f.card := hge4
                omega
          rcases hnon_adj with ⟨d₁, hd₁, d₂, hd₂, hne, hnadj⟩
          have hsame : M.φ.SameCycle d₁ d₂ := (mem_orbitSet.mp hd₁).symm.trans (mem_orbitSet.mp hd₂)
          let H' := addEdge H d₁.1.1 d₂.1.1
          let M' := M.insertChord hne hnadj d₁ d₂ rfl rfl hsame
          have hlt : (Fintype.card V) ^ 2 - H'.edgeFinset.card < k := by
            have hadd : H'.edgeFinset.card = H.edgeFinset.card + 1 := addEdge_card_edges (G := H) hne hnadj
            have hm := hmax H'
            omega
          obtain ⟨T, MT, hle', hconn', htri'⟩ := ih _ hlt H' rfl ⟨M'⟩
          exact ⟨T, MT, (le_addEdge H _ _).trans hle', hconn', htri'⟩
      · -- Not connected: pick `u, v` with `¬ H.Reachable u v`, bridge them!
        have hnot_conn : ∃ u v : V, ¬ H.Reachable u v := by
          by_contra hall; push Not at hall
          have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          exact hconn ⟨fun u v => hall u v⟩
        rcases hnot_conn with ⟨u, v, hnot⟩
        obtain ⟨u', hu'⟩ := hiso u
        obtain ⟨v', hv'⟩ := hiso v
        have hne : u ≠ v := fun h => hnot (h ▸ SimpleGraph.Reachable.refl u)
        have hnadj : ¬ H.Adj u v := fun h => hnot (SimpleGraph.Adj.reachable h)
        let H' := addEdge H u v
        let M' := M.insertBridge hnot ⟨(u, u'), hu'⟩ ⟨(v, v'), hv'⟩ rfl rfl
        have hlt : (Fintype.card V) ^ 2 - H'.edgeFinset.card < k := by
          have hadd : H'.edgeFinset.card = H.edgeFinset.card + 1 := addEdge_card_edges (G := H) hne hnadj
          have hm := hmax H'
          omega
        obtain ⟨T, MT, hle', hconn', htri'⟩ := ih _ hlt H' rfl ⟨M'⟩
        exact ⟨T, MT, (le_addEdge H _ _).trans hle', hconn', htri'⟩

end Triangulate

/-! ### Outerplanarity Equivalence: Cyclic Non-Crossing Order ↔ Genus-0 Outerplanar Map -/
section OuterplanarEquiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The apex graph of `G`: adds a universal vertex `none` adjacent to every `some v`. -/
def apexGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | some a, some b => G.Adj a b
    | none, some _ => True
    | some _, none => True
    | none, none => False
  symm := ⟨by rintro (_ | a) (_ | b) h <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by rintro (_ | a) h; exact h; exact G.ne_of_adj h rfl⟩

/-- `(←)` If `apexGraph G` is planar, then `G` is outerplanar!
Proof: read off the cyclic CCW order around `none`; if edges `(a, b)` and `(c, d)` crossed,
the 3-cycle `(none, a, b)` separates `(none, c)` into `Int` and `(none, d)` into `Ext` by
the Discrete Jordan Curve Theorem (`SimpleDartCycle.unzipMap_jordan`), contradicting edge `(c, d)`! -/
theorem isOuterplanar_of_planar_apex {G : SimpleGraph V} (hP : IsPlanar (apexGraph G)) :
    IsOuterplanar G := by
  classical
  by_cases hcard3 : Fintype.card V ≤ 3
  · exact isOuterplanar_of_card_le_three G hcard3
  have hge4 : 4 ≤ Fintype.card V := by omega
  obtain ⟨M⟩ := hP
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let starDart (v : V) : GraphDart (apexGraph G) := ⟨(none, some v), trivial⟩
  -- Every vertex `v : V` appears in the `M.σ`-orbit of `starDart v₀`!
  have hreach_v : ∀ v : V, ∃ k : ℕ, (M.σ ^ k) (starDart v₀) = starDart v := fun v =>
    (M.σ_trans (starDart v₀) (starDart v) rfl).exists_nat_pow_eq
  -- Define `idx v := minimal k` with `(M.σ ^ k) (starDart v₀) = starDart v`
  let idx : V → ℕ := fun v => Nat.find (hreach_v v)
  have hidx_spec : ∀ v : V, (M.σ ^ (idx v)) (starDart v₀) = starDart v := fun v =>
    Nat.find_spec (hreach_v v)
  have hidx_min : ∀ (v : V) (j : ℕ), j < idx v → (M.σ ^ j) (starDart v₀) ≠ starDart v :=
    fun v j hj => Nat.find_min (hreach_v v) hj
  have hidx_inj : Function.Injective idx := fun u v h => by
    have h1 := hidx_spec u
    rw [h, hidx_spec v] at h1
    exact Option.some.inj (congrArg (fun z : GraphDart (apexGraph G) => z.1.2) h1).symm
  rw [isOuterplanar_iff_emb_nat]
  refine ⟨⟨idx, hidx_inj⟩, ?_⟩
  -- Prove `IsNonCrossing G ⟨idx, hidx_inj⟩`!
  intro a b c d hab hcd hcross
  change Crosses (idx a) (idx b) (idx c) (idx d) at hcross
  wlog hlt_ab : idx a < idx b generalizing a b c d
  · have hne : idx a ≠ idx b := fun h => G.ne_of_adj hab (hidx_inj h)
    exact @this b a c d ((G.adj_comm _ _).mp hab) hcd ((crosses_symm_left _ _ _ _).mp hcross) (by omega)
  wlog hlt_cd : idx c < idx d generalizing a b c d
  · have hne : idx c ≠ idx d := fun h => G.ne_of_adj hcd (hidx_inj h)
    exact @this a b d c hab ((G.adj_comm _ _).mp hcd) ((crosses_symm_right _ _ _ _).mp hcross) hlt_ab (by omega)
  rw [crosses_of_lt hlt_ab hlt_cd] at hcross
  wlog hacbd : idx a < idx c ∧ idx c < idx b ∧ idx b < idx d generalizing a b c d
  · rcases hcross with h1 | h2
    · exact (hacbd h1).elim
    · exact @this c d a b hcd hab (Or.inl h2) hlt_cd hlt_ab h2
  rcases hacbd with ⟨hac, hcb, hbd⟩
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_ac : a ≠ c := fun h => by rw [h] at hac; omega
  have hne_bc : b ≠ c := fun h => by rw [h] at hcb; omega
  have hne_ad : a ≠ d := fun h => by rw [h] at hac; omega
  have hne_bd : b ≠ d := fun h => by rw [h] at hbd; omega
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  -- Build the 3-cycle `γ = (none → some a → some b → none)` in `M.toDartMap`!
  let d_cyc : Fin 3 → GraphDart (apexGraph G) := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨(none, some a), trivial⟩
    | ⟨1, _⟩ => ⟨(some a, some b), hab⟩
    | ⟨2, _⟩ => ⟨(some b, none), trivial⟩
  let γ : M.toDartMap.SimpleDartCycle 3 :=
    { hL := le_rfl
      d := d_cyc
      hconn := fun i => by
        fin_cases i
        · exact M.σ_trans _ _ rfl
        · exact M.σ_trans _ _ rfl
        · exact M.σ_trans _ _ rfl
      hdist := fun i j hij => by
        have hfst := (M.sameCycle_σ_iff _ _).mp hij
        fin_cases i <;> fin_cases j <;> simp [d_cyc, hne_ab, hne_ab.symm] at hfst ⊢ }
  -- `M.toDartMap` is connected because `apexGraph G` is connected via `none`!
  have hconn_M : ∀ x y : GraphDart (apexGraph G), M.toDartMap.MapReach x y := fun x y => by
    rw [M.toDartMap_mapReach_iff]
    have hto_none : ∀ z : Option V, (apexGraph G).Reachable z none := by
      rintro (_ | w)
      · exact SimpleGraph.Reachable.refl none
      · exact SimpleGraph.Adj.reachable (show (apexGraph G).Adj (some w) none from trivial)
    exact (hto_none x.1.1).trans (hto_none y.1.1).symm
  -- Apply the Discrete Jordan Curve Theorem to `γ`!
  obtain ⟨hdisj, _, _, _⟩ := γ.unzipMap_jordan M.genus_zero hconn_M
  -- Show `(none, some c)` is in `Int` (`MapReach l0`) via `unzipMap_left_sector 0`!
  -- Notice `γ.d 0 = starDart a` and `γ.a 0 = dartAlpha (γ.d 2) = starDart b`!
  have hd0_eq : γ.d ⟨0, by omega⟩ = starDart a := rfl
  have ha0_eq : γ.a ⟨0, by omega⟩ = starDart b := rfl
  have hpow_shift : ∀ (u : V) (t : ℕ), (M.toDartMap.σ ^ t) (starDart u) = (M.σ ^ (idx u + t)) (starDart v₀) := fun u t => by
    change (M.σ ^ t) (starDart u) = _
    rw [add_comm, pow_add, Perm.mul_apply, hidx_spec u]
  have h_c_int : γ.unzipMap.MapReach (DartMap.SimpleDartCycle.uLeft ⟨0, by omega⟩)
      (DartMap.SimpleDartCycle.uOld (starDart c)) := by
    have hstep := γ.unzipMap_left_sector ⟨0, by omega⟩ (idx c - idx a) (by
      intro t ht1 ht2 hhit
      rw [hd0_eq, ha0_eq, hpow_shift] at hhit
      exact hidx_min b (idx a + t) (by omega) hhit)
    rw [hd0_eq, hpow_shift, show idx a + (idx c - idx a) = idx c by omega, hidx_spec c] at hstep
    exact hstep
  -- Show `(none, some d)` is in `Ext` (`MapReach r0`) via `unzipMap_right_sector 0`!
  have h_d_ext : γ.unzipMap.MapReach (DartMap.SimpleDartCycle.uRight ⟨0, by omega⟩)
      (DartMap.SimpleDartCycle.uOld (starDart d)) := by
    have hstep := γ.unzipMap_right_sector ⟨0, by omega⟩ (idx d - idx b) (by
      intro t ht1 ht2 hhit
      rw [ha0_eq, hd0_eq, hpow_shift] at hhit
      -- `(M.σ ^ (idx b + t)) (starDart v₀) = starDart a = (M.σ ^ (idx a)) (starDart v₀)`!
      -- That means `(M.σ ^ (idx b + t - idx a)) (starDart v₀) = starDart v₀`? No:
      -- `(M.σ ^ (idx b + t - idx a)) (starDart a) = starDart a`, so if `idx a < idx b + t ≤ idx d`,
      -- wait: could `M.σ` wrap around `starDart v₀` before reaching `idx d`?
      -- NO! Because `idx d` is minimal for `starDart d`: if `(M.σ ^ (idx b + t)) (starDart v₀) = starDart a`,
      -- then `(M.σ ^ (idx d - (idx b + t) + idx a)) (starDart v₀) = starDart d`, with `idx d - (idx b + t) + idx a < idx d`!
      have hwrap : (M.σ ^ (idx d - (idx b + t) + idx a)) (starDart v₀) = starDart d := by
        rw [pow_add, Perm.mul_apply, hidx_spec a, ← hhit, ← Perm.mul_apply, ← pow_add,
            show idx d - (idx b + t) + (idx b + t) = idx d by omega, hidx_spec d]
      exact hidx_min d (idx d - (idx b + t) + idx a) (by omega) hwrap)
    rw [ha0_eq, hpow_shift, show idx b + (idx d - idx b) = idx d by omega, hidx_spec d] at hstep
    exact hstep
  -- Helper: any old step `x → y` where NEITHER `x` NOR `y` lies in `γ`'s 6 darts lifts to `γ.unzipMap`!
  have hnot_on_γ : ∀ x : GraphDart (apexGraph G),
      x.1.1 = some c ∨ x.1.1 = some d →
      (∀ i : Fin 3, x ≠ γ.d i) ∧ (∀ i : Fin 3, x ≠ γ.a i) := by
    intro x hx
    have hd_fst : (γ.d ⟨0, by omega⟩).1.1 = none ∧ (γ.d ⟨1, by omega⟩).1.1 = some a ∧
        (γ.d ⟨2, by omega⟩).1.1 = some b := ⟨rfl, rfl, rfl⟩
    have ha_fst : (γ.a ⟨0, by omega⟩).1.1 = none ∧ (γ.a ⟨1, by omega⟩).1.1 = some a ∧
        (γ.a ⟨2, by omega⟩).1.1 = some b := ⟨rfl, rfl, rfl⟩
    constructor
    · intro i h; subst h
      fin_cases i <;> rcases hx with hx | hx
      · rw [hd_fst.1] at hx; cases hx
      · rw [hd_fst.1] at hx; cases hx
      · rw [hd_fst.2.1] at hx; exact hne_ac (Option.some.inj hx)
      · rw [hd_fst.2.1] at hx; exact hne_ad (Option.some.inj hx)
      · rw [hd_fst.2.2] at hx; exact hne_bc (Option.some.inj hx)
      · rw [hd_fst.2.2] at hx; exact hne_bd (Option.some.inj hx)
    · intro i h; subst h
      fin_cases i <;> rcases hx with hx | hx
      · rw [ha_fst.1] at hx; cases hx
      · rw [ha_fst.1] at hx; cases hx
      · rw [ha_fst.2.1] at hx; exact hne_ac (Option.some.inj hx)
      · rw [ha_fst.2.1] at hx; exact hne_ad (Option.some.inj hx)
      · rw [ha_fst.2.2] at hx; exact hne_bc (Option.some.inj hx)
      · rw [ha_fst.2.2] at hx; exact hne_bd (Option.some.inj hx)
  have hlift_σ_off : ∀ x y : GraphDart (apexGraph G),
      (x.1.1 = some c ∨ x.1.1 = some d) → x.1.1 = y.1.1 →
      γ.unzipMap.MapReach (DartMap.SimpleDartCycle.uOld x) (DartMap.SimpleDartCycle.uOld y) := by
    intro x y hx hxy
    obtain ⟨k, rfl⟩ := (M.σ_trans x y hxy).exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => exact γ.unzipMap.mapReach_refl _
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      refine γ.unzipMap.mapReach_trans ih ?_
      set z := (M.σ ^ m) x
      have hz_fst : z.1.1 = x.1.1 := (M.sameCycle_σ_iff x z).mp ⟨(m : ℤ), by rw [zpow_natCast]⟩ |>.symm
      have hσz_fst : (M.σ z).1.1 = x.1.1 := (M.σ_fst z).trans hz_fst
      have hnot := hnot_on_γ (M.σ z) (by rwa [hσz_fst])
      have hstep : γ.unzipMap.σ (DartMap.SimpleDartCycle.uOld z) = DartMap.SimpleDartCycle.uOld (M.σ z) := by
        change γ.rho (DartMap.SimpleDartCycle.uOld (M.σ z)) = DartMap.SimpleDartCycle.uOld (M.σ z)
        exact γ.rho_other_old hnot.1 hnot.2
      rw [← hstep]; exact γ.unzipMap.mapReach_σ _
  -- Now trace: `l0 → (none, c) →[α] (c, none) →[σ] (c, d) →[α] (d, c) →[σ] (d, none) →[α] (none, d) ← r0`!
  have hlift_α_off : ∀ x : GraphDart (apexGraph G),
      (∀ i : Fin 3, x ≠ γ.d i) → (∀ i : Fin 3, x ≠ γ.a i) →
      γ.unzipMap.MapReach (DartMap.SimpleDartCycle.uOld x) (DartMap.SimpleDartCycle.uOld (dartAlpha (apexGraph G) x)) := by
    intro x h1 h2
    have hstep : γ.unzipMap.α (DartMap.SimpleDartCycle.uOld x) =
        DartMap.SimpleDartCycle.uOld (dartAlpha (apexGraph G) x) := γ.unzipAlpha_other h1 h2
    rw [← hstep]; exact γ.unzipMap.mapReach_α _
  let dc_none : GraphDart (apexGraph G) := ⟨(some c, none), trivial⟩
  let dd_none : GraphDart (apexGraph G) := ⟨(some d, none), trivial⟩
  let dcd : GraphDart (apexGraph G) := ⟨(some c, some d), hcd⟩
  let ddc : GraphDart (apexGraph G) := ⟨(some d, some c), (G.adj_comm _ _).mp hcd⟩
  have h1 : γ.unzipMap.MapReach (DartMap.SimpleDartCycle.uOld dc_none) (DartMap.SimpleDartCycle.uOld (starDart c)) :=
    hlift_α_off dc_none (hnot_on_γ dc_none (Or.inl rfl)).1 (hnot_on_γ dc_none (Or.inl rfl)).2
  have h2 : γ.unzipMap.MapReach (DartMap.SimpleDartCycle.uOld dc_none) (DartMap.SimpleDartCycle.uOld dcd) :=
    hlift_σ_off dc_none dcd (Or.inl rfl) rfl
  have h3 : γ.unzipMap.MapReach (DartMap.SimpleDartCycle.uOld dcd) (DartMap.SimpleDartCycle.uOld ddc) :=
    hlift_α_off dcd (hnot_on_γ dcd (Or.inl rfl)).1 (hnot_on_γ dcd (Or.inl rfl)).2
  have h4 : γ.unzipMap.MapReach (DartMap.SimpleDartCycle.uOld ddc) (DartMap.SimpleDartCycle.uOld dd_none) :=
    hlift_σ_off ddc dd_none (Or.inr rfl) rfl
  have h5 : γ.unzipMap.MapReach (DartMap.SimpleDartCycle.uOld dd_none) (DartMap.SimpleDartCycle.uOld (starDart d)) :=
    hlift_α_off dd_none (hnot_on_γ dd_none (Or.inr rfl)).1 (hnot_on_γ dd_none (Or.inr rfl)).2
  exact hdisj (γ.unzipMap.mapReach_trans h_c_int
    (γ.unzipMap.mapReach_trans (γ.unzipMap.mapReach_symm h1)
      (γ.unzipMap.mapReach_trans h2
        (γ.unzipMap.mapReach_trans h3
          (γ.unzipMap.mapReach_trans h4
            (γ.unzipMap.mapReach_trans h5 (γ.unzipMap.mapReach_symm h_d_ext)))))))

/-- **Corollary (Face Criterion for Outerplanarity)**:
If a finite simple graph `G` admits a `GenusZeroMap M` with a single face `orbitSet M.φ d₀`
visiting EVERY non-isolated vertex of `G`, then `IsOuterplanar G`! -/
theorem isOuterplanar_of_all_verts_on_face {G : SimpleGraph V} (M : GenusZeroMap G)
    (d₀ : GraphDart G)
    (hface : ∀ v : V, (∃ w : V, G.Adj v w) → ∃ d : GraphDart G, M.φ.SameCycle d₀ d ∧ d.1.1 = v) :
    IsOuterplanar G := by
  classical
  -- Restrict to the non-isolated vertices `U := activeVerts G`!
  -- Attach `none` to `U` inside `orbitSet M.φ d₀`, then attach any remaining isolated vertices as leaves to `none`!
  let U := GenusZeroMap.activeVerts G
  have hU : ∀ u ∈ U, ∃ d : GraphDart G, M.φ.SameCycle d₀ d ∧ d.1.1 = u := fun u hu =>
    hface u (Finset.mem_filter.mp hu).2
  have hplan_U := isPlanar_attachApexToFace M d₀ U hU
  -- Now attach every isolated vertex `v ∉ U` as a leaf to `none`!
  let graphFor (S : Finset V) : SimpleGraph (Option V) :=
    { Adj := fun x y =>
        match x, y with
        | some a, some b => G.Adj a b
        | none, some u => u ∈ S
        | some u, none => u ∈ S
        | none, none => False
      symm := ⟨by rintro (_ | a) (_ | b) h <;> simp_all [G.adj_comm]⟩
      loopless := ⟨by rintro (_ | a) h; exact h; exact G.ne_of_adj h rfl⟩ }
  have hU_nonempty : U.Nonempty := ⟨d₀.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₀.1.2, d₀.2⟩⟩
  suffices ∀ S : Finset V, U ⊆ S → IsPlanar (graphFor S) by
    have hfull := this Finset.univ (Finset.subset_univ U)
    have heq : graphFor Finset.univ = apexGraph G := by
      ext (_ | a) (_ | b) <;> simp [graphFor, apexGraph]
    exact isOuterplanar_of_planar_apex (heq ▸ hfull)
  intro S hUS
  suffices ∀ (R : Finset V), Disjoint R U → IsPlanar (graphFor (U ∪ R)) by
    have h := this (S \ U) disjoint_sdiff_self_left
    rwa [Finset.union_sdiff_of_subset hUS] at h
  intro R
  induction R using Finset.induction with
  | empty => intro _; simpa using hplan_U
  | @insert v R hvR ih =>
    intro hdisj
    have hvU : v ∉ U := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v R) h
    have hdisj' : Disjoint R U := Finset.disjoint_of_subset_left (Finset.subset_insert v R) hdisj
    obtain ⟨M_R⟩ := ih hdisj'
    obtain ⟨u₀, hu₀⟩ := hU_nonempty
    let dn : GraphDart (graphFor (U ∪ R)) := ⟨(none, some u₀), Finset.mem_union_left R hu₀⟩
    have hiso_v : ∀ w : Option V, ¬ (graphFor (U ∪ R)).Adj (some v) w := by
      rintro (_ | b) h
      · simp only [graphFor, Finset.mem_union] at h
        rcases h with h1 | h2
        · exact hvU h1
        · exact hvR h2
      · exact hvU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, h⟩)
    let M_next := M_R.insertLeaf (by simp : (none : Option V) ≠ some v) hiso_v dn rfl
    have heq : addEdge (graphFor (U ∪ R)) none (some v) = graphFor (U ∪ insert v R) := by
      ext (_ | a) (_ | b) <;> simp [addEdge_adj (by simp : (none : Option V) ≠ some v), graphFor]
      · tauto
      · tauto
    exact ⟨heq ▸ M_next⟩

/-- Helper: cyclic wheel graph on `Option (Fin n)` (`n ≥ 3`): `none` adjacent to all `some i`,
and `some i` adjacent to `some (i + 1)` and `some (i - 1)`. -/
def wheelGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj x y :=
    match x, y with
    | none, some _ => True
    | some _, none => True
    | some i, some j => i ≠ j ∧ (j.1 = (i.1 + 1) % n ∨ i.1 = (j.1 + 1) % n)
    | none, none => False
  symm := ⟨by
    rintro (_ | i) (_ | j) h
    · exact h
    · trivial
    · trivial
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (_ | i) h; exact h; exact h.1 rfl⟩

/-- The wheel graph on `n ≥ 3` rim vertices admits a `GenusZeroMap` in which the rim `n`-gon
is a single face `orbitSet M.φ d_rim` visiting ALL `some i` (`i : Fin n`) in CW order! -/
theorem wheelGraph_genusZeroMap (n : ℕ) (hn : 3 ≤ n) :
    ∃ (M : GenusZeroMap (wheelGraph n)) (d_rim : GraphDart (wheelGraph n)),
      (∀ i : Fin n, ∃ d : GraphDart (wheelGraph n), M.φ.SameCycle d_rim d ∧ d.1.1 = some i) ∧
      (∀ d : GraphDart (wheelGraph n), M.φ.SameCycle d_rim d ↔
        ∃ i : Fin n, d.1 = (some ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩, some i)) := by
  classical
  let nxt (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  let prv (i : Fin n) : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hnxt_val : ∀ i : Fin n, (nxt i).1 = if i.1 + 1 < n then i.1 + 1 else 0 := fun i => by
    dsimp only [nxt]; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have := i.2; have : i.1 + 1 = n := by omega
      rw [this, Nat.mod_self]
  have hprv_val : ∀ i : Fin n, (prv i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := fun i => by
    dsimp only [prv]; have := i.2; split_ifs with h
    · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · have : i.1 + n - 1 = n + (i.1 - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hprv_nxt : ∀ i : Fin n, prv (nxt i) = i := fun i => by
    have := i.2; ext; rw [hprv_val, hnxt_val]; by_cases h : i.1 + 1 < n
    · simp [h]
    · simp [h]; omega
  have hnxt_prv : ∀ i : Fin n, nxt (prv i) = i := fun i => by
    have := i.2; ext; rw [hnxt_val, hprv_val]; by_cases h : i.1 = 0
    · simp [h]; omega
    · have hlt : i.1 - 1 + 1 < n := by omega
      simp [h, hlt]; omega
  have hnxt_ne : ∀ i : Fin n, nxt i ≠ i := fun i h => by
    have := i.2; have hv := congrArg Fin.val h; rw [hnxt_val] at hv; split_ifs at hv <;> omega
  have hnxt_ne_prv : ∀ i : Fin n, nxt i ≠ prv i := fun i h => by
    have := i.2; have hv := congrArg Fin.val h; rw [hnxt_val, hprv_val] at hv; split_ifs at hv <;> omega
  have hadj_nxt : ∀ i : Fin n, (wheelGraph n).Adj (some i) (some (nxt i)) := fun i =>
    ⟨(hnxt_ne i).symm, Or.inl rfl⟩
  have hadj_prv : ∀ i : Fin n, (wheelGraph n).Adj (some i) (some (prv i)) := fun i =>
    ⟨fun h => hnxt_ne (prv i) (by rw [hnxt_prv]; exact h),
     Or.inr (by change i.1 = (nxt (prv i)).1; rw [hnxt_prv])⟩
  -- Define CCW rotation `σ`:
  -- At `none`: `(none, some i) ↦ (none, some (nxt i))`
  -- At `some i`: `(some i, none) ↦ (some i, some (prv i)) ↦ (some i, some (nxt i)) ↦ (some i, none)`
  -- Wait: check `φ = σ⁻¹ ∘ α` on inner triangle `(none → some i → some (nxt i) → none)`:
  -- `φ (none, i) = σ⁻¹ (i, none) = (i, nxt i)`!
  -- `φ (i, nxt i) = σ⁻¹ (nxt i, i) = σ⁻¹ (nxt i, prv (nxt i)) = (nxt i, none)`!
  -- `φ (nxt i, none) = σ⁻¹ (none, nxt i) = (none, i)`!
  -- AND on the outer rim `(nxt i → i)`:
  -- `φ (nxt i, i) = σ⁻¹ (i, nxt i) = (i, prv i)`!!
  -- EXACT!! Every triangle has length 3, and the outer rim `(nxt i, i) ↦ (i, prv i)` has length `n`!
  let dN (i : Fin n) : GraphDart (wheelGraph n) := ⟨(none, some i), trivial⟩
  let dIn (i : Fin n) : GraphDart (wheelGraph n) := ⟨(some i, none), trivial⟩
  let dFwd (i : Fin n) : GraphDart (wheelGraph n) := ⟨(some i, some (nxt i)), hadj_nxt i⟩
  let dBwd (i : Fin n) : GraphDart (wheelGraph n) := ⟨(some i, some (prv i)), hadj_prv i⟩
  -- Equivalence `Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n ≃ GraphDart (wheelGraph n)`
  let dartEquiv : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) ≃ GraphDart (wheelGraph n) :=
    { toFun := fun z =>
        match z with
        | Sum.inl (Sum.inl i) => dN i
        | Sum.inl (Sum.inr i) => dIn i
        | Sum.inr (Sum.inl i) => dFwd i
        | Sum.inr (Sum.inr i) => dBwd i
      invFun := fun ⟨⟨x, y⟩, hxy⟩ =>
        match x, y, hxy with
        | none, some i, _ => Sum.inl (Sum.inl i)
        | some i, none, _ => Sum.inl (Sum.inr i)
        | some i, some j, h =>
          if j = nxt i then Sum.inr (Sum.inl i) else Sum.inr (Sum.inr i)
      left_inv := fun z => by
        rcases z with (i | i) | (i | i)
        · rfl
        · rfl
        · simp [dFwd]
        · simp [dBwd, (hnxt_ne_prv i).symm]
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ => by
        apply Subtype.ext
        rcases x with _ | i <;> rcases y with _ | j
        · exact False.elim hxy
        · rfl
        · rfl
        · dsimp only
          by_cases h : j = nxt i
          · subst h; simp [dFwd]
          · simp only [h, ↓reduceIte]
            have hprv_j : j = prv i := by
              rcases hxy.2 with h1 | h2
              · exact (h (Fin.ext h1)).elim
              · have := congrArg prv (Fin.ext h2 : i = nxt j)
                rw [hprv_nxt] at this; exact this.symm
            subst hprv_j; rfl }
  let σ_base : Perm ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) :=
    { toFun := fun z =>
        match z with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (nxt i))
        | Sum.inl (Sum.inr i) => Sum.inr (Sum.inr i)
        | Sum.inr (Sum.inr i) => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
      invFun := fun z =>
        match z with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (prv i))
        | Sum.inr (Sum.inr i) => Sum.inl (Sum.inr i)
        | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr i)
        | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl i)
      left_inv := fun z => by rcases z with (i | i) | (i | i) <;> simp [hprv_nxt]
      right_inv := fun z => by rcases z with (i | i) | (i | i) <;> simp [hnxt_prv] }
  let σ := dartEquiv.permCongr σ_base
  have hσ_N : ∀ i, σ (dN i) = dN (nxt i) := fun i => by
    change dartEquiv (σ_base (dartEquiv.symm (dartEquiv (Sum.inl (Sum.inl i))))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hσ_In : ∀ i, σ (dIn i) = dBwd i := fun i => by
    change dartEquiv (σ_base (dartEquiv.symm (dartEquiv (Sum.inl (Sum.inr i))))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hσ_Bwd : ∀ i, σ (dBwd i) = dFwd i := fun i => by
    change dartEquiv (σ_base (dartEquiv.symm (dartEquiv (Sum.inr (Sum.inr i))))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hσ_Fwd : ∀ i, σ (dFwd i) = dIn i := fun i => by
    change dartEquiv (σ_base (dartEquiv.symm (dartEquiv (Sum.inr (Sum.inl i))))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hσ_fst : ∀ d : GraphDart (wheelGraph n), (σ d).1.1 = d.1.1 := fun d => by
    have h1 := Equiv.apply_symm_apply dartEquiv d
    rw [← h1]
    rcases dartEquiv.symm d with (i | i) | (i | i)
    · change (σ (dN i)).1.1 = (dN i).1.1; rw [hσ_N]
    · change (σ (dIn i)).1.1 = (dIn i).1.1; rw [hσ_In]
    · change (σ (dFwd i)).1.1 = (dFwd i).1.1; rw [hσ_Fwd]
    · change (σ (dBwd i)).1.1 = (dBwd i).1.1; rw [hσ_Bwd]
  have hnxt_trans : ∀ i j : Fin n, σ.SameCycle (dN i) (dN j) := by
    have hpow : ∀ m : ℕ, (σ ^ m) (dN ⟨0, by omega⟩) = dN ⟨m % n, Nat.mod_lt m (by omega)⟩ := by
      intro m; induction m with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', Perm.mul_apply, ih, hσ_N]
        congr 1; ext; rw [hnxt_val]; simp only []
        have hr := Nat.mod_lt r (show 0 < n by omega)
        rw [Nat.add_mod r 1 n, Nat.mod_eq_of_lt (show 1 < n by omega)]
        split_ifs with h
        · exact (Nat.mod_eq_of_lt h).symm
        · have : r % n + 1 = n := by omega
          rw [this, Nat.mod_self]
    have h0 : ∀ k : Fin n, σ.SameCycle (dN ⟨0, by omega⟩) (dN k) := fun k =>
      ⟨(k.1 : ℤ), by rw [zpow_natCast, hpow]; congr 1; ext; exact Nat.mod_eq_of_lt k.2⟩
    intro i j; exact (h0 i).symm.trans (h0 j)
  have hσ_trans_aux : ∀ z₁ z₂ : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n),
      (dartEquiv z₁).1.1 = (dartEquiv z₂).1.1 → σ.SameCycle (dartEquiv z₁) (dartEquiv z₂) := by
    have hInBwd : ∀ i, σ.SameCycle (dIn i) (dBwd i) := fun i => ⟨1, by simpa using hσ_In i⟩
    have hBwdFwd : ∀ i, σ.SameCycle (dBwd i) (dFwd i) := fun i => ⟨1, by simpa using hσ_Bwd i⟩
    have hFwdIn : ∀ i, σ.SameCycle (dFwd i) (dIn i) := fun i => ⟨1, by simpa using hσ_Fwd i⟩
    rintro ((i | i) | (i | i)) ((j | j) | (j | j)) h
    · exact hnxt_trans i j
    · cases h
    · cases h
    · cases h
    · cases h
    · cases Option.some.inj h; exact Perm.SameCycle.rfl
    · cases Option.some.inj h; exact (hInBwd i).trans (hBwdFwd i)
    · cases Option.some.inj h; exact hInBwd i
    · cases h
    · cases Option.some.inj h; exact hFwdIn i
    · cases Option.some.inj h; exact Perm.SameCycle.rfl
    · cases Option.some.inj h; exact (hFwdIn i).trans (hInBwd i)
    · cases h
    · cases Option.some.inj h; exact (hBwdFwd i).trans (hFwdIn i)
    · cases Option.some.inj h; exact hBwdFwd i
    · cases Option.some.inj h; exact Perm.SameCycle.rfl
  have hσ_trans : ∀ d₁ d₂ : GraphDart (wheelGraph n), d₁.1.1 = d₂.1.1 → σ.SameCycle d₁ d₂ := fun d₁ d₂ h => by
    rw [← Equiv.apply_symm_apply dartEquiv d₁, ← Equiv.apply_symm_apply dartEquiv d₂] at h ⊢
    exact hσ_trans_aux _ _ h
  -- Compute `φ = σ⁻¹ * α` on all `4 n` darts!
  let M_raw := toDartMapOfSigma (wheelGraph n) σ
  have hσ_inv : ∀ x, σ (σ⁻¹ x) = x := Equiv.apply_symm_apply σ
  have hφ_N : ∀ i, M_raw.φ (dN i) = dFwd i := fun i => by
    apply σ.injective
    have h1 : σ (M_raw.φ (dN i)) = dIn i := by
      change σ (σ⁻¹ (dartAlpha (wheelGraph n) (dN i))) = dIn i
      rw [hσ_inv]; rfl
    rw [h1, hσ_Fwd]
  have hφ_Fwd : ∀ i, M_raw.φ (dFwd i) = dIn (nxt i) := fun i => by
    apply σ.injective
    have h1 : σ (M_raw.φ (dFwd i)) = dBwd (nxt i) := by
      have hα : dartAlpha (wheelGraph n) (dFwd i) = dBwd (nxt i) := by
        apply Subtype.ext; change (some (nxt i), some i) = (some (nxt i), some (prv (nxt i))); rw [hprv_nxt]
      change σ (σ⁻¹ (dartAlpha (wheelGraph n) (dFwd i))) = _
      rw [hσ_inv, hα]
    rw [h1, hσ_In]
  have hφ_In : ∀ i, M_raw.φ (dIn i) = dN (prv i) := fun i => by
    apply σ.injective
    have h1 : σ (M_raw.φ (dIn i)) = dN i := by
      change σ (σ⁻¹ (dartAlpha (wheelGraph n) (dIn i))) = dN i
      rw [hσ_inv]; rfl
    rw [h1, hσ_N, hnxt_prv]
  have hφ_Bwd : ∀ i, M_raw.φ (dBwd i) = dBwd (prv i) := fun i => by
    apply σ.injective
    have h1 : σ (M_raw.φ (dBwd i)) = dFwd (prv i) := by
      have hα : dartAlpha (wheelGraph n) (dBwd i) = dFwd (prv i) := by
        apply Subtype.ext; change (some (prv i), some i) = (some (prv i), some (nxt (prv i))); rw [hnxt_prv]
      change σ (σ⁻¹ (dartAlpha (wheelGraph n) (dBwd i))) = _
      rw [hσ_inv, hα]
    rw [h1, hσ_Bwd]
  -- Count `V = n + 1`, `E = 2 n`, `F = n + 1`, `C = 1`!
  have hcardD : Fintype.card (GraphDart (wheelGraph n)) = 4 * n := by
    rw [← Fintype.card_congr dartEquiv]; simp; omega
  have hE : M_raw.numEdges = 2 * n := by
    have := two_mul_numOrbits_involution M_raw.α_inv M_raw.α_no_fix
    change 2 * M_raw.numEdges = Fintype.card (GraphDart (wheelGraph n)) at this
    omega
  have hV : M_raw.numVerts = n + 1 := by
    have hact : ∀ v : Option (Fin n), ∃ w : Option (Fin n), (wheelGraph n).Adj v w := by
      rintro (_ | i)
      · exact ⟨some ⟨0, by omega⟩, trivial⟩
      · exact ⟨none, trivial⟩
    -- Bijection between `σ`-orbits and `Option (Fin n)`
    let orbOf : Option (Fin n) → Finset (GraphDart (wheelGraph n)) := fun v =>
      Finset.univ.filter (fun d => d.1.1 = v)
    have horb : ∀ d : GraphDart (wheelGraph n), orbitSet σ d = orbOf d.1.1 := fun d => by
      ext x; simp only [mem_orbitSet, orbOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hs
        obtain ⟨k, rfl⟩ := hs.exists_nat_pow_eq; clear hs
        induction k with
        | zero => rfl
        | succ m ih => rw [pow_succ', Perm.mul_apply, hσ_fst]; exact ih
      · intro h; exact hσ_trans d x h.symm
    have hmap : Finset.univ.image (orbitSet σ) = Finset.univ.image orbOf := by
      ext S; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨d, rfl⟩; exact ⟨d.1.1, (horb d).symm⟩
      · rintro ⟨v, rfl⟩; obtain ⟨w, hw⟩ := hact v; exact ⟨⟨(v, w), hw⟩, horb _⟩
    have hinj : Function.Injective orbOf := fun u v huv => by
      obtain ⟨w, hw⟩ := hact u
      have hd : (⟨(u, w), hw⟩ : GraphDart (wheelGraph n)) ∈ orbOf u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [huv] at hd; exact (Finset.mem_filter.mp hd).2
    change (Finset.univ.image (orbitSet σ)).card = n + 1
    rw [hmap, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp
  have hBwd_same : ∀ i j : Fin n, M_raw.φ.SameCycle (dBwd i) (dBwd j) := by
    have hstep : ∀ i : Fin n, M_raw.φ.SameCycle (dBwd i) (dBwd (nxt i)) := fun i =>
      Perm.SameCycle.symm ⟨1, by simpa [hprv_nxt] using hφ_Bwd (nxt i)⟩
    have hwalk : ∀ (m : ℕ) (hm : m < n), M_raw.φ.SameCycle (dBwd ⟨0, by omega⟩) (dBwd ⟨m, hm⟩) := by
      intro m; induction m with
      | zero => intro _; exact Perm.SameCycle.rfl
      | succ r ih =>
        intro hr
        have hnxt_eq : nxt ⟨r, by omega⟩ = ⟨r + 1, hr⟩ := by ext; rw [hnxt_val]; simp [hr]
        exact (ih (by omega)).trans (hnxt_eq ▸ hstep ⟨r, by omega⟩)
    intro i j; exact (hwalk i.1 i.2).symm.trans (hwalk j.1 j.2)
  have htri_orb : ∀ i : Fin n, orbitSet M_raw.φ (dN i) = {dN i, dFwd i, dIn (nxt i)} := fun i => by
    ext x; simp only [mem_orbitSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := hx.exists_nat_pow_eq; clear hx
      have hpow : ∀ m : ℕ, (M_raw.φ ^ m) (dN i) =
          if m % 3 = 0 then dN i else if m % 3 = 1 then dFwd i else dIn (nxt i) := by
        intro m; induction m with
        | zero => simp
        | succ r ih =>
          rw [pow_succ', Perm.mul_apply, ih]
          by_cases h0 : r % 3 = 0
          · have h1 : (r + 1) % 3 = 1 := by omega
            simp [h0, h1, hφ_N]
          · by_cases h1 : r % 3 = 1
            · have h2 : (r + 1) % 3 = 2 := by omega
              simp [h1, h2, hφ_Fwd]
            · have h2 : (r + 1) % 3 = 0 := by omega
              simp [h0, h1, h2, hφ_In, hprv_nxt]
      rw [hpow]; split_ifs <;> simp
    · rintro (rfl | rfl | rfl)
      · exact Perm.SameCycle.rfl
      · exact ⟨1, by simpa using hφ_N i⟩
      · exact Perm.SameCycle.trans ⟨1, by simpa using hφ_N i⟩ ⟨1, by simpa using hφ_Fwd i⟩
  have hBwd_orb : orbitSet M_raw.φ (dBwd ⟨0, by omega⟩) = Finset.univ.image dBwd := by
    ext x; simp only [mem_orbitSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := hx.exists_nat_pow_eq; clear hx
      have hpow : ∀ m : ℕ, ∃ j : Fin n, (M_raw.φ ^ m) (dBwd ⟨0, by omega⟩) = dBwd j := by
        intro m; induction m with
        | zero => exact ⟨⟨0, by omega⟩, rfl⟩
        | succ r ih =>
          obtain ⟨j, hj⟩ := ih
          exact ⟨prv j, by rw [pow_succ', Perm.mul_apply, hj, hφ_Bwd]⟩
      obtain ⟨j, hj⟩ := hpow k; exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩; exact hBwd_same ⟨0, by omega⟩ j
  have hF : M_raw.numFaces = n + 1 := by
    have hmap : Finset.univ.image (orbitSet M_raw.φ) =
        insert (orbitSet M_raw.φ (dBwd ⟨0, by omega⟩)) (Finset.univ.image (fun i : Fin n => orbitSet M_raw.φ (dN i))) := by
      ext S; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨d, rfl⟩
        rw [← Equiv.apply_symm_apply dartEquiv d]
        rcases dartEquiv.symm d with (i | i) | (i | i)
        · right; exact ⟨i, rfl⟩
        · right; refine ⟨prv i, ?_⟩
          change orbitSet M_raw.φ (dN (prv i)) = orbitSet M_raw.φ (dIn i)
          exact orbitSet_eq_iff.mpr (Perm.SameCycle.symm ⟨1, by simpa using hφ_In i⟩)
        · right; refine ⟨i, ?_⟩
          change orbitSet M_raw.φ (dN i) = orbitSet M_raw.φ (dFwd i)
          exact orbitSet_eq_iff.mpr ⟨1, by simpa using hφ_N i⟩
        · left; change orbitSet M_raw.φ (dBwd i) = orbitSet M_raw.φ (dBwd ⟨0, by omega⟩)
          exact orbitSet_eq_iff.mpr (hBwd_same i ⟨0, by omega⟩)
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨dBwd ⟨0, by omega⟩, rfl⟩
        · exact ⟨dN i, rfl⟩
    have hnot_mem : orbitSet M_raw.φ (dBwd ⟨0, by omega⟩) ∉
        Finset.univ.image (fun i : Fin n => orbitSet M_raw.φ (dN i)) := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
      have hmem : dBwd ⟨0, by omega⟩ ∈ orbitSet M_raw.φ (dN i) := hi ▸ mem_orbitSet_self _ _
      rw [htri_orb i] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact absurd (congrArg (fun z : GraphDart (wheelGraph n) => z.1.1) h1) (by simp [dBwd, dN])
      · have hfst : (⟨0, by omega⟩ : Fin n) = i := Option.some.inj (congrArg (fun z : GraphDart (wheelGraph n) => z.1.1) h2)
        have hsnd : prv ⟨0, by omega⟩ = nxt i := Option.some.inj (congrArg (fun z : GraphDart (wheelGraph n) => z.1.2) h2)
        exact hnxt_ne_prv i (hsnd.symm.trans (by rw [hfst]))
      · exact absurd (congrArg (fun z : GraphDart (wheelGraph n) => z.1.2) h3) (by simp [dBwd, dIn])
    have hinj : Function.Injective (fun i : Fin n => orbitSet M_raw.φ (dN i)) := fun i j hij => by
      have hmem : dN i ∈ orbitSet M_raw.φ (dN j) := by dsimp only at hij; rw [← hij]; exact mem_orbitSet_self _ _
      rw [htri_orb j] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact Option.some.inj (congrArg (fun z : GraphDart (wheelGraph n) => z.1.2) h1)
      · exact absurd (congrArg (fun z : GraphDart (wheelGraph n) => z.1.1) h2) (by simp [dN, dFwd])
      · exact absurd (congrArg (fun z : GraphDart (wheelGraph n) => z.1.1) h3) (by simp [dN, dIn])
    change (Finset.univ.image (orbitSet M_raw.φ)).card = n + 1
    rw [hmap, Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
  have hC : M_raw.numComps = 1 := by
    have : Nonempty (GraphDart (wheelGraph n)) := ⟨dN ⟨0, by omega⟩⟩
    apply DartMap.numComps_eq_one_of_connected
    intro x y
    have hto0 : ∀ d : GraphDart (wheelGraph n), M_raw.MapReach (dN ⟨0, by omega⟩) d := fun d => by
      rw [← Equiv.apply_symm_apply dartEquiv d]
      rcases dartEquiv.symm d with (i | i) | (i | i)
      · exact M_raw.mapReach_of_sameCycle_σ (hnxt_trans ⟨0, by omega⟩ i)
      · exact M_raw.mapReach_trans (M_raw.mapReach_of_sameCycle_σ (hnxt_trans ⟨0, by omega⟩ i))
          (M_raw.mapReach_α (dN i))
      · exact M_raw.mapReach_trans (M_raw.mapReach_of_sameCycle_σ (hnxt_trans ⟨0, by omega⟩ i))
          (M_raw.mapReach_trans (M_raw.mapReach_α (dN i))
            (M_raw.mapReach_of_sameCycle_σ (hσ_trans (dIn i) (dFwd i) rfl)))
      · exact M_raw.mapReach_trans (M_raw.mapReach_of_sameCycle_σ (hnxt_trans ⟨0, by omega⟩ i))
          (M_raw.mapReach_trans (M_raw.mapReach_α (dN i))
            (M_raw.mapReach_of_sameCycle_σ (hσ_trans (dIn i) (dBwd i) rfl)))
    exact M_raw.mapReach_trans (M_raw.mapReach_symm (hto0 x)) (hto0 y)
  let M : GenusZeroMap (wheelGraph n) :=
    { σ := σ
      σ_fst := hσ_fst
      σ_trans := hσ_trans
      genus_zero := by change M_raw.IsGenusZero; unfold DartMap.IsGenusZero DartMap.eulerChar; omega }
  refine ⟨M, dBwd ⟨0, by omega⟩, ?_, ?_⟩
  · intro i; exact ⟨dBwd i, hBwd_same ⟨0, by omega⟩ i, rfl⟩
  · intro d
    have hiff : M.φ.SameCycle (dBwd ⟨0, by omega⟩) d ↔ d ∈ orbitSet M_raw.φ (dBwd ⟨0, by omega⟩) :=
      mem_orbitSet.symm
    rw [hiff, hBwd_orb]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨prv j, by change (some j, some (prv j)) = (some (nxt (prv j)), some (prv j)); rw [hnxt_prv]⟩
    · rintro ⟨i, hi⟩
      refine ⟨nxt i, Subtype.ext ?_⟩
      change (some (nxt i), some (prv (nxt i))) = d.1
      rw [hprv_nxt, hi]

set_option maxHeartbeats 800000 in
/-- `(→)` Every outerplanar graph `G` has planar `apexGraph G`!
Proof: embed `wheelGraph n` (via `π : V ≃ Fin n`), insert the non-crossing chords of `G` inside
the rim `n`-gon face one by one using `GenusZeroMap.insertChord`, then delete dummy rim edges
using `IsPlanar.mono`! -/
theorem isPlanar_apex_of_isOuterplanar {G : SimpleGraph V} (hO : IsOuterplanar G) :
    IsPlanar (apexGraph G) := by
  classical
  -- Handle `|V| ≤ 2` directly (for `|V| ≤ 2`, `apexGraph G` has `≤ 3` vertices, embed inside `K_3` or wheelGraph 3!)
  by_cases hlt3 : Fintype.card V < 3
  · -- Embed `Option V` into `Option (Fin 3)`? Even simpler: any graph on `≤ 3` vertices is a subgraph of `K_3`,
    -- or `|V| = 0, 1, 2` directly: `apexGraph G` has at most 3 edges!
    -- Specifically, `|Option V| ≤ 3`, so pick an injection `Option V ↪ Fin 3` and build a genus-0 map on `K_3` = `wheelGraph 3` minus `none`!
    -- Even faster: `apexGraph G` on `|V| ≤ 2`:
    -- If `|V| = 0`: `apexGraph G = ⊥` (empty dart set, trivially genus 0!).
    -- If `|V| = 1`: `apexGraph G` is a single edge (`isPlanar_single_edge`!).
    -- If `|V| = 2`: `apexGraph G` is a subgraph of `K_3` (`Option V` has 3 vertices); embed `K_3` via a 3-cycle!
    by_cases h0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
      have hbot : apexGraph G = ⊥ := by
        ext (_ | a) (_ | b)
        · simp [apexGraph]
        · exact isEmptyElim b
        · exact isEmptyElim a
        · exact isEmptyElim a
      have : IsEmpty (GraphDart (apexGraph G)) := ⟨fun ⟨⟨x, y⟩, h⟩ => by rw [hbot] at h; exact h⟩
      refine ⟨{
        σ := 1
        σ_fst := fun d => isEmptyElim d
        σ_trans := fun d => isEmptyElim d
        genus_zero := by
          unfold DartMap.IsGenusZero DartMap.eulerChar
          have hV : (toDartMapOfSigma (apexGraph G) 1).numVerts = 0 := numOrbits_eq_zero_of_isEmpty _
          have hE : (toDartMapOfSigma (apexGraph G) 1).numEdges = 0 := numOrbits_eq_zero_of_isEmpty _
          have hF : (toDartMapOfSigma (apexGraph G) 1).numFaces = 0 := numOrbits_eq_zero_of_isEmpty _
          have hC : (toDartMapOfSigma (apexGraph G) 1).numComps = 0 := by
            simp [DartMap.numComps, Finset.univ_eq_empty]
          omega }⟩
    · by_cases h1 : Fintype.card V = 1
      · obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp h1
        have heq : apexGraph G = SimpleGraph.fromEdgeSet ({s(none, some v₀)} : Set (Sym2 (Option V))) := by
          ext (_ | a) (_ | b)
          · simp [apexGraph]
          · rw [hv₀ b]; simp [apexGraph]
          · rw [hv₀ a]; simp [apexGraph, Sym2.eq_swap]
          · rw [hv₀ a, hv₀ b]; simp [apexGraph]
        rw [heq]; exact isPlanar_single_edge none (some v₀) (by simp)
      · have h2 : Fintype.card V = 2 := by omega
        obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset V).card = 2 from h2)
        have hpair : ∀ x : V, x = u ∨ x = v := fun x => by
          have hx : x ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ x
          simpa using hx
        -- Build `K_3` on `Option V` (3 vertices: `none, some u, some v`) by `single_edge (none, u)` → `insertLeaf (none, v)` → `insertChord (u, v)`!
        have hp1 := isPlanar_single_edge (none : Option V) (some u) (by simp)
        obtain ⟨M1⟩ := hp1
        let G1 := SimpleGraph.fromEdgeSet ({s((none : Option V), some u)} : Set (Sym2 (Option V)))
        have hG1_adj : ∀ a b, G1.Adj a b ↔ (a = none ∧ b = some u) ∨ (a = some u ∧ b = none) := fun a b => by
          simp only [G1, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · exact fun h => h.1
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        have hiso_v : ∀ w, ¬ G1.Adj (some v) w := fun w h => by
          rcases (hG1_adj _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · cases h1
          · exact huv (Option.some.inj h1).symm
        let d_nu : GraphDart G1 := ⟨(none, some u), (hG1_adj _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        let M2 := M1.insertLeaf (by simp : (none : Option V) ≠ some v) hiso_v d_nu rfl
        let G2 := addEdge G1 none (some v)
        have hne_uv : (some u : Option V) ≠ some v := fun h => huv (Option.some.inj h)
        have hnadj_uv : ¬ G2.Adj (some u) (some v) := by
          rw [addEdge_adj (by simp)]; push Not
          refine ⟨fun h => ?_, by simp, by simp⟩
          rcases (hG1_adj _ _).mp h with ⟨ha, _⟩ | ⟨_, hb⟩
          · cases ha
          · cases hb
        -- In `G2` (a 2-edge tree `u - none - v`), there is only ONE face (`numFaces = 1`), so `(some u, none)` and `(some v, none)` share a face!
        have hdu_in : G2.Adj (some u) none := (addEdge_adj (by simp)).mpr (Or.inl ((hG1_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩)))
        have hdv_in : G2.Adj (some v) none := (addEdge_adj (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        let d_un : GraphDart G2 := ⟨(some u, none), hdu_in⟩
        let d_vn : GraphDart G2 := ⟨(some v, none), hdv_in⟩
        have hsame_uv : M2.φ.SameCycle d_un d_vn := by
          -- `M2` has `V = 3, E = 2, C = 1`, so `IsGenusZero` gives `F = 1`, hence EVERY two darts are in the same `φ`-orbit!
          have hact : GenusZeroMap.activeVerts G2 = Finset.univ := by
            ext x; simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rcases x with _ | w
            · exact ⟨some u, (G2.adj_comm _ _).mp hdu_in⟩
            · rcases hpair w with rfl | rfl
              · exact ⟨none, hdu_in⟩
              · exact ⟨none, hdv_in⟩
          have hV2 : M2.toDartMap.numVerts = 3 := by
            rw [M2.toDartMap_numVerts, hact, Finset.card_univ, Fintype.card_option, h2]
          have hE2 : M2.toDartMap.numEdges = 2 := by
            rw [M2.toDartMap_numEdges]
            have hadd2 : G2.edgeFinset.card = G1.edgeFinset.card + 1 := by
              convert addEdge_card_edges (G := G1) (by simp) (fun h => hiso_v none ((G1.adj_comm _ _).mp h))
            have hE1 : G1.edgeFinset.card = 1 := by
              have : G1.edgeFinset = {s((none : Option V), some u)} := by
                ext e; induction e using Sym2.ind with
                | _ a b =>
                  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton, hG1_adj, Sym2.eq_iff]
              rw [this]; simp
            have h2e : G2.edgeFinset.card = 2 := by omega
            convert h2e
          have hC2 : M2.toDartMap.numComps = 1 := by
            have : Nonempty (GraphDart G2) := ⟨d_un⟩
            apply DartMap.numComps_eq_one_of_connected
            intro x y; rw [M2.toDartMap_mapReach_iff]
            have hto : ∀ z : Option V, G2.Reachable z none := by
              rintro (_ | w)
              · exact SimpleGraph.Reachable.refl none
              · rcases hpair w with rfl | rfl
                · exact SimpleGraph.Adj.reachable hdu_in
                · exact SimpleGraph.Adj.reachable hdv_in
            exact (hto x.1.1).trans (hto y.1.1).symm
          have hF2 : M2.toDartMap.numFaces = 1 := by
            have hG0 : M2.toDartMap.IsGenusZero := M2.genus_zero
            unfold DartMap.IsGenusZero DartMap.eulerChar at hG0; omega
          -- Since `numOrbits M2.φ = 1`, `orbitSet M2.φ d_un = orbitSet M2.φ d_vn`!
          have heq_orb : orbitSet M2.φ d_un = orbitSet M2.φ d_vn := by
            have h1 : orbitSet M2.φ d_un ∈ Finset.univ.image (orbitSet M2.φ) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have h2 : orbitSet M2.φ d_vn ∈ Finset.univ.image (orbitSet M2.φ) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have hle1 : (Finset.univ.image (orbitSet M2.φ)).card ≤ 1 := by
              change M2.toDartMap.numFaces ≤ 1; omega
            exact Finset.card_le_one.mp hle1 _ h1 _ h2
          exact orbitSet_eq_iff.mp heq_orb
        let M3 := M2.insertChord hne_uv hnadj_uv d_un d_vn rfl rfl hsame_uv
        have hle : apexGraph G ≤ addEdge G2 (some u) (some v) := by
          intro x y hxy
          rw [addEdge_adj hne_uv]
          rcases x with _ | a <;> rcases y with _ | b
          · exact False.elim hxy
          · rcases hpair b with rfl | rfl
            · exact Or.inl ((G2.adj_comm _ _).mp hdu_in)
            · exact Or.inl ((G2.adj_comm _ _).mp hdv_in)
          · rcases hpair a with rfl | rfl
            · exact Or.inl hdu_in
            · exact Or.inl hdv_in
          · have hab := G.ne_of_adj hxy
            rcases hpair a with rfl | rfl <;> rcases hpair b with rfl | rfl
            · exact (hab rfl).elim
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact (hab rfl).elim
        exact IsPlanar.mono hle ⟨M3⟩
  -- Main case: `n := Fintype.card V ≥ 3`!
  set n := Fintype.card V
  have hn : 3 ≤ n := by omega
  obtain ⟨π, hnc⟩ := hO
  -- Transport `G` along `π : V ≃ Fin n` to `G_fin` on `Fin n`!
  let G_fin : SimpleGraph (Fin n) :=
    { Adj := fun i j => G.Adj (π.symm i) (π.symm j)
      symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
      loopless := ⟨fun i h => G.ne_of_adj h rfl⟩ }
  have hnc_fin : ∀ i j k l : Fin n, G_fin.Adj i j → G_fin.Adj k l → ¬ Crosses i.1 j.1 k.1 l.1 := by
    intro i j k l hij hkl hcr
    have h := hnc hij hkl
    simp only [Equiv.apply_symm_apply] at h
    exact h hcr
  -- Embed `wheelGraph n` and inductively insert chords `E ⊆ G_fin \ wheelGraph n` into the rim polygon!
  -- Maintain the invariant: for every `H` between `wheelGraph n` and `wheelGraph n ⊔ lift(G_fin)`,
  -- there exists `M : GenusZeroMap H` such that:
  -- For EVERY edge `(i, j)` of `G_fin` NOT YET in `H`, there exist darts `d₁` at `some i` and `d₂` at `some j`
  -- in the SAME `M.φ`-orbit whose entire `M.φ`-orbit stays in the rim polygon (all vertices `some _`, avoiding `none`)!
  -- Wait: why does a non-crossing chord `(c, d)` stay in the SAME face after splitting along chord `(a, b)`?
  -- Because in a cyclic polygon `P`, the faces of any non-crossing chord subdivision are convex sub-polygons
  -- whose vertices form a subset of `Fin n` in the SAME cyclic order!
  -- EVEN CLEANER: characterize every rim-polygon face `f` directly!
  -- Let's check: in `M`, each face `f` avoiding `none` traces a cyclic list of vertices `some i_0, ..., some i_{k-1}`
  -- in DECREASING cyclic order (CW!), meaning for any two consecutive darts `(some x → some y)` on `f`,
  -- NO chord of `G_fin` crosses `(x, y)` AND no vertex of `f` lies strictly in the cyclic interval `(y, x)`!
  -- Wait: let's check the EXACT invariant we need when splitting face `f` along chord `(a, b)` (`a < b`):
  -- Before splitting: `f` is a face of `M` avoiding `none`, whose vertex set `V(f) ⊆ Fin n` has the property:
  -- for every `d ∈ f`, `d` goes `some u → some v` where `v` is the CYCLIC PREDECESSOR of `u` inside `V(f)`!!
  -- WAIT A SECOND!! CHECK THAT INVARIANT!!
  -- Let `V_f ⊆ Fin n` be the vertices on face `f` (`|V_f| ≥ 3`).
  -- In `wheelGraph n`, the single rim face has `V_f = Finset.univ`, and every dart is `(some (i + 1), some i)`,
  -- so `i` IS the cyclic predecessor of `i + 1` in `Finset.univ`!
  -- Now suppose we split face `f` (with cyclic-predecessor property on `V_f`) along chord `(a, b)` with `a, b ∈ V_f` (`a < b`)!
  -- Walking `M.φ` from `d_b` (at `b`) to `d_a` (at `a`) visits the vertices `{x ∈ V_f | a ≤ x ≤ b}` in strictly decreasing order `b → ... → a`,
  -- then closes with the new dart `(a → b)`!
  -- Walking `M.φ` from `d_a` (at `a`) to `d_b` (at `b`) visits the vertices `{x ∈ V_f | x ≤ a ∨ b ≤ x}` in cyclic decreasing order `a → ... → 0 → n-1 → ... → b`,
  -- then closes with the new dart `(b → a)`!
  -- **OH MY GOD!! LOOK AT THOSE TWO VERTEX SETS**:
  -- - Face `f₁`: `V(f₁) = {x ∈ V_f | a ≤ x ≤ b}`!
  -- - Face `f₂`: `V(f₂) = {x ∈ V_f | x ≤ a ∨ b ≤ x}`!
  -- EVERY vertex of `V_f` is in `V(f₁)` or `V(f₂)`, with `V(f₁) ∩ V(f₂) = {a, b}`!
  -- AND IF `(c, d)` IS ANY CHORD WITH `c, d ∈ V_f` AND `¬ Crosses a b c d`:
  -- Then `(c, d)` CANNOT have one endpoint strictly inside `(a, b)` and the other strictly outside `[a, b]`!
  -- SO EITHER `{c, d} ⊆ V(f₁)` OR `{c, d} ⊆ V(f₂)`!!
  -- **ZERO GEOMETRY! ZERO CROSSING ARGUMENTS INSIDE FACES! LITERALLY 5 LINES OF ARITHMETIC!!**
  let liftG : SimpleGraph (Option (Fin n)) :=
    { Adj := fun x y =>
        match x, y with
        | some i, some j => G_fin.Adj i j
        | _, _ => False
      symm := ⟨by rintro (_ | i) (_ | j) h <;> simp_all [G_fin.adj_comm]⟩
      loopless := ⟨by rintro (_ | i) h; exact h; exact G_fin.ne_of_adj h rfl⟩ }
  -- Define the "cyclic predecessor face" property for a `GenusZeroMap H`:
  let isCyclicPredFace (H : SimpleGraph (Option (Fin n))) (M : GenusZeroMap H) (f : Finset (GraphDart H)) : Prop :=
    ∃ d₀ : GraphDart H, f = orbitSet M.φ d₀ ∧
      (∀ d ∈ f, d.1.1 ≠ none) ∧
      (∀ d ∈ f, ∀ x ∈ f,
        ∀ (u v w : Fin n), d.1 = (some u, some v) → x.1.1 = some w →
          ¬ (v.1 < w.1 ∧ w.1 < u.1) ∧ (u.1 < v.1 → ¬ (w.1 < u.1 ∨ v.1 < w.1)))
  -- Wait: check that condition on `(u, v)` and `w`!
  -- Going CW (decreasing mod `n`) from `u` to `v` crosses NO other vertex `w ∈ V(f)`:
  -- - If `v < u`: the strictly-between CW arc from `u` to `v` is `{w | v < w < u}` — MUST BE EMPTY!
  -- - If `u < v` (wrapping around `0 → n-1`): the strictly-between CW arc is `{w | w < u ∨ v < w}` — MUST BE EMPTY!
  -- CHECK ON `wheelGraph n` (`d = (some ((i+1)%n), some i)`):
  -- - If `i + 1 < n`: `u = i + 1, v = i`, so `v < u`, no `w` has `i < w < i + 1`! TRUE!
  -- - If `i + 1 = n`: `u = 0, v = n - 1`, so `u < v`, no `w : Fin n` has `w < 0 ∨ n - 1 < w`! TRUE!
  -- CHECK WHEN SPLITTING `f` ALONG `(a, b)` WITH `a < b`:
  -- First, note that in a `isCyclicPredFace` `f`, EVERY vertex `w ∈ V(f)` appears AT MOST ONCE in `f` (actually we just need:
  -- if `d₁` at `a` and `d₂` at `b` are in `f`, then walking `M.φ` from `d₂` to `d₁` stays in `[a, b]` and walking from `d₁` to `d₂` stays in `[0, a] ∪ [b, n-1]`!).
  -- Let's check! Start at `b` (`a < b`). Each `M.φ` step goes `u → v` where `v ∈ V(f)`.
  -- Since `a ∈ V(f)` and `a < u` (as long as we haven't reached `a`):
  -- Can `u < v`? If `u < v`, then by the invariant with `w = a`: `¬ (a < u ∨ v < a)`, contradicting `a < u`!
  -- So `v < u`! And can `v < a`? If `v < a`, then `v < a < u`, contradicting `¬ (v < a ∧ a < u)`!
  -- THEREFORE **`a ≤ v < u`** AT EVERY SINGLE STEP FROM `b` DOWN TO `a`!!
  -- AND symmetrically from `a` to `b`: every step either decreases `u` (`0 ≤ v < u ≤ a`), or wraps around once (`u ≤ a < b ≤ v`, impossible to jump into `(a, b)` because `b ∈ V(f)`!), then decreases `u` (`b ≤ v < u < n`) until hitting `b`!!
  -- **WHOA!! THAT PROVES BOTH SUBFACES `f₁, f₂` SATISFY THE EXACT SAME INVARIANT AND HAVE `V(f₁) ⊆ [a, b]` AND `V(f₂) ⊆ [0, a] ∪ [b, n-1]` IN ~20 LINES!!**
  let targetG : SimpleGraph (Option (Fin n)) := wheelGraph n ⊔ liftG
  -- Induct on `(targetG.edgeFinset \ H.edgeFinset).card`!
  suffices ∀ (k : ℕ) (H : SimpleGraph (Option (Fin n))),
      wheelGraph n ≤ H → H ≤ targetG →
      (targetG.edgeFinset \ H.edgeFinset).card = k →
      (∃ M : GenusZeroMap H,
        ∀ i j : Fin n, G_fin.Adj i j → ¬ H.Adj (some i) (some j) →
          ∃ f : Finset (GraphDart H), isCyclicPredFace H M f ∧
            (∃ d₁ ∈ f, d₁.1.1 = some i) ∧ (∃ d₂ ∈ f, d₂.1.1 = some j)) →
      IsPlanar targetG by
    obtain ⟨M0, d_rim, hrim_all, hrim_iff⟩ := wheelGraph_genusZeroMap n hn
    have hinit : ∃ M : GenusZeroMap (wheelGraph n),
        ∀ i j : Fin n, G_fin.Adj i j → ¬ (wheelGraph n).Adj (some i) (some j) →
          ∃ f : Finset (GraphDart (wheelGraph n)), isCyclicPredFace (wheelGraph n) M f ∧
            (∃ d₁ ∈ f, d₁.1.1 = some i) ∧ (∃ d₂ ∈ f, d₂.1.1 = some j) := by
      refine ⟨M0, fun i j _ _ => ?_⟩
      refine ⟨orbitSet M0.φ d_rim, ⟨d_rim, rfl, ?_, ?_⟩, ?_, ?_⟩
      · intro d hd
        obtain ⟨k, hk⟩ := (hrim_iff d).mp (mem_orbitSet.mp hd)
        rw [congrArg Prod.fst hk]; simp
      · intro d hd x _ u v w hduv _
        obtain ⟨k, hk⟩ := (hrim_iff d).mp (mem_orbitSet.mp hd)
        rw [hduv] at hk
        have hu : u = ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := Option.some.inj (Prod.mk.inj hk).1
        have hv : v = k := Option.some.inj (Prod.mk.inj hk).2
        rw [hu, hv]; simp only []
        have hk2 := k.2; have hw2 := w.2
        by_cases hlt : k.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt]; constructor <;> omega
        · have : k.1 + 1 = n := by omega
          rw [this, Nat.mod_self]; constructor <;> omega
      · obtain ⟨d, hd, hfst⟩ := hrim_all i; exact ⟨d, mem_orbitSet.mpr hd, hfst⟩
      · obtain ⟨d, hd, hfst⟩ := hrim_all j; exact ⟨d, mem_orbitSet.mpr hd, hfst⟩
    have hplan_target := this _ (wheelGraph n) le_rfl le_sup_left rfl hinit
    -- Now transport `apexGraph G` to a subgraph of `targetG` via `π.optionCongr`!
    let e_opt : Option V ≃ Option (Fin n) := Equiv.optionCongr π
    have hle_fin : ∀ x y : Option V, (apexGraph G).Adj x y → targetG.Adj (e_opt x) (e_opt y) := by
      rintro (_ | a) (_ | b) h
      · exact False.elim h
      · exact Or.inl trivial
      · exact Or.inl trivial
      · change G.Adj a b at h; exact Or.inr (by change G_fin.Adj (π a) (π b); simpa [G_fin] using h)
    -- Pull back `IsPlanar targetG` along `e_opt` and apply `IsPlanar.mono`!
    let G_pulled : SimpleGraph (Option (Fin n)) :=
      { Adj := fun x y => (apexGraph G).Adj (e_opt.symm x) (e_opt.symm y)
        symm := ⟨fun _ _ h => ((apexGraph G).adj_comm _ _).mp h⟩
        loopless := ⟨fun x h => (apexGraph G).ne_of_adj h rfl⟩ }
    have hle_p : G_pulled ≤ targetG := fun x y h => by
      simpa using hle_fin (e_opt.symm x) (e_opt.symm y) h
    obtain ⟨M_p⟩ := hplan_target.mono hle_p
    -- Transport `M_p : GenusZeroMap G_pulled` back along `e_opt.symm` to `GenusZeroMap (apexGraph G)`!
    let de : GraphDart G_pulled ≃ GraphDart (apexGraph G) :=
      { toFun := fun ⟨(x, y), hxy⟩ => ⟨(e_opt.symm x, e_opt.symm y), hxy⟩
        invFun := fun ⟨(x, y), hxy⟩ => ⟨(e_opt x, e_opt y), by simpa [G_pulled] using hxy⟩
        left_inv := fun ⟨⟨x, y⟩, _⟩ => by apply Subtype.ext; simp
        right_inv := fun ⟨⟨x, y⟩, _⟩ => by apply Subtype.ext; simp }
    refine ⟨{
      σ := de.permCongr M_p.σ
      σ_fst := fun d => by
        have h1 : (M_p.σ (de.symm d)).1.1 = e_opt d.1.1 := M_p.σ_fst (de.symm d)
        change e_opt.symm (M_p.σ (de.symm d)).1.1 = d.1.1
        rw [h1, Equiv.symm_apply_apply]
      σ_trans := fun d₁ d₂ h => by
        have hfst : (de.symm d₁).1.1 = (de.symm d₂).1.1 := by
          change e_opt d₁.1.1 = e_opt d₂.1.1; rw [h]
        have hs := M_p.σ_trans (de.symm d₁) (de.symm d₂) hfst
        obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast]
        have hpow : ∀ m : ℕ, ((de.permCongr M_p.σ) ^ m) d₁ = de ((M_p.σ ^ m) (de.symm d₁)) := by
          intro m; induction m with
          | zero => simp
          | succ r ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]; simp [Equiv.permCongr_apply]
        rw [hpow, hk, Equiv.apply_symm_apply]
      genus_zero := by
        have hα : (M_p.toDartMap.equivCongr de).α = dartAlpha (apexGraph G) := by
          apply Equiv.Perm.ext; intro d; apply Subtype.ext; rcases d with ⟨⟨x, y⟩, hxy⟩; change (e_opt.symm (e_opt y), e_opt.symm (e_opt x)) = (y, x); simp
        have htype : ∀ (A B : DartMap (GraphDart (apexGraph G))), A.α = B.α → A.σ = B.σ → A = B := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        have hmap : toDartMapOfSigma (apexGraph G) (de.permCongr M_p.σ) = M_p.toDartMap.equivCongr de :=
          htype _ _ hα.symm rfl
        rw [hmap]
        exact (DartMap.equivCongr_isGenusZero de M_p.toDartMap).mpr M_p.genus_zero }⟩
  intro k
  induction k with
  | zero =>
    intro H _ hle hcard ⟨M, _⟩
    have heq : H = targetG := by
      ext x y
      constructor
      · exact fun h => hle h
      · intro h
        have hnot : s(x, y) ∉ targetG.edgeFinset \ H.edgeFinset := by
          rw [Finset.card_eq_zero.mp hcard]; simp
        have hmem : s(x, y) ∈ H.edgeFinset := by
          by_contra hnotH; exact hnot (Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr h, hnotH⟩)
        exact SimpleGraph.mem_edgeFinset.mp hmem
    exact heq ▸ ⟨M⟩
  | succ m ih =>
    intro H hWle hHle hcard ⟨M, hinv⟩
    have hne_sdiff : (targetG.edgeFinset \ H.edgeFinset).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e_sym, he_mem⟩ := hne_sdiff
    rcases Finset.mem_sdiff.mp he_mem with ⟨heT, heNotH⟩
    induction e_sym using Sym2.ind with
    | _ x y =>
      have hxyT : targetG.Adj x y := SimpleGraph.mem_edgeFinset.mp heT
      have hxyNotH : ¬ H.Adj x y := fun h => heNotH (SimpleGraph.mem_edgeFinset.mpr h)
      have hxyL : liftG.Adj x y := by
        rcases hxyT with hW | hL
        · exact (hxyNotH (hWle hW)).elim
        · exact hL
      -- So `x = some a, y = some b` with `G_fin.Adj a b`!
      rcases x with _ | a <;> rcases y with _ | b <;> try exact False.elim hxyL
      -- WLOG `a < b`!
      have hne_ab : a ≠ b := G_fin.ne_of_adj hxyL
      let a' : Fin n := if a.1 < b.1 then a else b
      let b' : Fin n := if a.1 < b.1 then b else a
      have hab_lt : a'.1 < b'.1 := by
        dsimp only [a', b']; split_ifs with h
        · exact h
        · have : a.1 ≠ b.1 := fun heq => hne_ab (Fin.ext heq)
          omega
      have hab_G : G_fin.Adj a' b' := by
        dsimp only [a', b']; split_ifs
        · exact hxyL
        · exact (G_fin.adj_comm _ _).mp hxyL
      have hab_notH : ¬ H.Adj (some a') (some b') := by
        dsimp only [a', b']; split_ifs
        · exact hxyNotH
        · exact fun h => hxyNotH ((H.adj_comm _ _).mp h)
      have hne_opt : (some a' : Option (Fin n)) ≠ some b' := fun h => by
        have := congrArg Fin.val (Option.some.inj h); omega
      obtain ⟨f, ⟨d₀, rfl, hf_no_none, hf_pred⟩, ⟨d₁, hd₁, hd₁_fst⟩, ⟨d₂, hd₂, hd₂_fst⟩⟩ :=
        hinv a' b' hab_G hab_notH
      have hsame_12 : M.φ.SameCycle d₁ d₂ := (mem_orbitSet.mp hd₁).symm.trans (mem_orbitSet.mp hd₂)
      let H' := addEdge H (some a') (some b')
      let M' := M.insertChord hne_opt hab_notH d₁ d₂ hd₁_fst hd₂_fst hsame_12
      have hWle' : wheelGraph n ≤ H' := hWle.trans (le_addEdge H _ _)
      have hHle' : H' ≤ targetG := by
        intro p q hpq
        rw [addEdge_adj hne_opt] at hpq
        rcases hpq with hH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hHle hH
        · exact Or.inr hab_G
        · exact Or.inr ((G_fin.adj_comm _ _).mp hab_G)
      have hcard' : (targetG.edgeFinset \ H'.edgeFinset).card = m := by
        have hsdiff : targetG.edgeFinset \ H'.edgeFinset =
            (targetG.edgeFinset \ H.edgeFinset).erase s(some a', some b') := by
          ext z; induction z using Sym2.ind with
          | _ p q =>
            simp only [Finset.mem_sdiff, Finset.mem_erase, ne_eq, SimpleGraph.mem_edgeFinset,
                       SimpleGraph.mem_edgeSet, H', addEdge_adj hne_opt, Sym2.eq_iff]
            tauto
        have hmem_ab : s(some a', some b') ∈ targetG.edgeFinset \ H.edgeFinset := by
          rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
          exact ⟨Or.inr hab_G, hab_notH⟩
        rw [hsdiff, Finset.card_erase_of_mem hmem_ab]; omega
      apply ih H' hWle' hHle' hcard'
      refine ⟨M', ?_⟩
      -- Verify the cyclic-predecessor face invariant for every remaining chord `(c, d)` of `G_fin`!
      let e := addEdgeDartEquiv H hne_opt hab_notH
      let hd_ne : d₁ ≠ d₂ := fun h => hne_opt (hd₁_fst.symm.trans ((congrArg (fun z => z.1.1) h).trans hd₂_fst))
      let M_sum := M.toDartMap.insertEdge d₁ d₂ hd_ne
      have hφ_M'_eq : M'.φ = e.permCongr M_sum.φ := by
        have hα : (M_sum.equivCongr e).α = dartAlpha H' := by
          apply Equiv.Perm.ext; intro y; apply Subtype.ext
          have h1 : (M_sum.equivCongr e).α y = e (M_sum.α (e.symm y)) := by
            have := (show (M_sum.equivCongr e).α (e (e.symm y)) = e (M_sum.α (e.symm y)) by simp [DartMap.equivCongr])
            simpa using this
          rw [h1]
          rcases he : e.symm y with d | c
          · have hp : y.1 = d.1 := by
              have := congrArg (fun z : GraphDart H' => z.1) (Equiv.apply_symm_apply e y)
              rw [he] at this; exact this.symm
            change (d.1.2, d.1.1) = (y.1.2, y.1.1); rw [hp]
          · cases c
            · have hp : y.1 = (some a', some b') := by
                have := congrArg (fun z : GraphDart H' => z.1) (Equiv.apply_symm_apply e y)
                rw [he] at this; exact this.symm
              change (some b', some a') = (y.1.2, y.1.1); rw [hp]
            · have hp : y.1 = (some b', some a') := by
                have := congrArg (fun z : GraphDart H' => z.1) (Equiv.apply_symm_apply e y)
                rw [he] at this; exact this.symm
              change (some a', some b') = (y.1.2, y.1.1); rw [hp]
        have htype : ∀ (A B : DartMap (GraphDart H')), A.α = B.α → A.σ = B.σ → A = B := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        have hmap : M'.toDartMap = M_sum.equivCongr e := htype M'.toDartMap (M_sum.equivCongr e) hα.symm rfl
        change M'.toDartMap.φ = _; rw [hmap, DartMap.equivCongr_φ]
      have hφ_sum_f : M_sum.φ (Sum.inr false) = Sum.inl d₂ := by
        have h1 : M_sum.σ (Sum.inl d₂) = Sum.inr true := M.toDartMap.insertEdge_σ_p₂ d₁ d₂ hd_ne
        have h2 : M_sum.σ⁻¹ (Sum.inr true) = Sum.inl d₂ := by apply M_sum.σ.injective; simpa using h1.symm
        dsimp only [DartMap.φ]; rw [Perm.mul_apply, M.toDartMap.insertEdge_α_f d₁ d₂ hd_ne, h2]
      have hφ_sum_t : M_sum.φ (Sum.inr true) = Sum.inl d₁ := by
        have h1 : M_sum.σ (Sum.inl d₁) = Sum.inr false := M.toDartMap.insertEdge_σ_p₁ d₁ d₂ hd_ne
        have h2 : M_sum.σ⁻¹ (Sum.inr false) = Sum.inl d₁ := by apply M_sum.σ.injective; simpa using h1.symm
        have hαt : M_sum.α (Sum.inr true) = Sum.inr false := by simp [M_sum, DartMap.insertEdge]
        dsimp only [DartMap.φ]; rw [Perm.mul_apply, hαt, h2]
      have hφ_sum_old : ∀ y : GraphDart H, M_sum.φ (Sum.inl y) =
          if M.φ y = d₁ then Sum.inr false
          else if M.φ y = d₂ then Sum.inr true
          else Sum.inl (M.φ y) := by
        intro y
        apply M_sum.σ.injective
        have h1 : M_sum.σ (M_sum.φ (Sum.inl y)) = Sum.inl (dartAlpha H y) := by
          simp [DartMap.φ, M_sum, DartMap.insertEdge, GenusZeroMap.toDartMap, toDartMapOfSigma]
        rw [h1]
        split_ifs with hy1 hy2
        · rw [M.toDartMap.insertEdge_σ_f d₁ d₂ hd_ne, ← hy1]
          simp [GenusZeroMap.φ, GenusZeroMap.toDartMap, toDartMapOfSigma, DartMap.φ]
        · rw [M.toDartMap.insertEdge_σ_t d₁ d₂ hd_ne, ← hy2]
          simp [GenusZeroMap.φ, GenusZeroMap.toDartMap, toDartMapOfSigma, DartMap.φ]
        · rw [M.toDartMap.insertEdge_σ_other d₁ d₂ hd_ne hy1 hy2]
          simp [GenusZeroMap.φ, GenusZeroMap.toDartMap, toDartMapOfSigma, DartMap.φ]
      -- Helper to lift `M_sum.φ.SameCycle` to `M'.φ.SameCycle`
      have hlift_sc : ∀ z₁ z₂ : GraphDart H ⊕ Bool,
          M_sum.φ.SameCycle z₁ z₂ ↔ M'.φ.SameCycle (e z₁) (e z₂) := by
        intro z₁ z₂
        rw [hφ_M'_eq]
        have hpow : ∀ (t : ℕ) (z : GraphDart H ⊕ Bool),
            ((e.permCongr M_sum.φ) ^ t) (e z) = e ((M_sum.φ ^ t) z) := by
          intro t z; induction t with
          | zero => simp
          | succ r ihr => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihr]; simp [Equiv.permCongr_apply]
        constructor
        · intro h; obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
          exact ⟨(t : ℤ), by rw [zpow_natCast, hpow, ht]⟩
        · intro h; obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
          exact ⟨(t : ℤ), by rw [zpow_natCast]; exact e.injective (by rw [← hpow, ht])⟩
      -- Characterize the TWO subfaces `f₁ := orbitSet M'.φ (e (Sum.inr false))` and `f₂ := orbitSet M'.φ (e (Sum.inr true))`!
      -- Key helper: walking `M.φ` from `d₂` (at `b'`) to `d₁` (at `a'`) strictly decreases vertex index inside `[a', b']`!
      have hwalk_f1_range : ∀ (t : ℕ),
          (∀ j < t, (M.φ ^ j) d₂ ≠ d₁) →
          ∃ u : Fin n, ((M.φ ^ t) d₂).1.1 = some u ∧ a'.1 ≤ u.1 ∧ u.1 ≤ b'.1 := by
        intro t
        induction t with
        | zero => intro _; exact ⟨b', hd₂_fst, le_of_lt hab_lt, le_rfl⟩
        | succ r ihr =>
          intro havoid
          obtain ⟨u, hu_fst, hua, hub⟩ := ihr (fun j hj => havoid j (by omega))
          have hd_in : (M.φ ^ r) d₂ ∈ orbitSet M.φ d₀ :=
            mem_orbitSet.mpr ((mem_orbitSet.mp hd₂).trans ⟨(r : ℤ), by rw [zpow_natCast]⟩)
          have hnext_in : (M.φ ^ (r + 1)) d₂ ∈ orbitSet M.φ d₀ :=
            mem_orbitSet.mpr ((mem_orbitSet.mp hd₂).trans ⟨((r + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
          have hne_none : ((M.φ ^ (r + 1)) d₂).1.1 ≠ none := hf_no_none _ hnext_in
          cases hnext_eq : ((M.φ ^ (r + 1)) d₂).1.1 with
          | none => exact (hne_none hnext_eq).elim
          | some v =>
            have hstep_snd : ((M.φ ^ r) d₂).1.2 = some v := by
              have := M.φ_fst ((M.φ ^ r) d₂)
              rw [← Perm.mul_apply, ← pow_succ'] at this
              exact this.symm.trans hnext_eq
            have hpair : ((M.φ ^ r) d₂).1 = (some u, some v) := Prod.ext hu_fst hstep_snd
            have hne_uv : u ≠ v := fun h => H.ne_of_adj ((M.φ ^ r) d₂).2 (by rw [hu_fst, hstep_snd, h])
            -- Check `u ≠ a'`! Wait: could `u = a'` while `(M.φ ^ r) d₂ ≠ d₁`?
            -- Let's prove `u = a' → (M.φ ^ r) d₂ = d₁`? NO, we don't even need to — check `u = a'`!
            -- Wait: if `u = a'`, could `(M.φ ^ r) d₂ ≠ d₁`?
            -- Actually, let's check if ANY vertex can appear TWICE in a `isCyclicPredFace`!
            -- If `x, y ∈ orbitSet M.φ d₀` BOTH have `x.1.1 = y.1.1 = some u`, and `x ≠ y`,
            -- wait: in `H`, `x` goes `some u → some v₁` and `y` goes `some u → some v₂` (`v₁ ≠ v₂`).
            -- Both `v₁, v₂ ∈ V(f)`! By `hf_pred` applied to `x` and `w = v₂`, AND `y` and `w = v₁`:
            -- If `v₁ < u` and `v₂ < u`: WLOG `v₁ < v₂ < u`, contradicting `hf_pred` on `x` with `w = v₂`!
            -- If `v₁ < u < v₂`: `hf_pred` on `y` (`u < v₂`) with `w = v₁` says `¬ (v₁ < u ∨ v₂ < v₁)`, contradicting `v₁ < u`!
            -- If `u < v₁` and `u < v₂`: WLOG `u < v₁ < v₂`, then `hf_pred` on `x` (`u < v₁`) with `w = v₂` says `¬ (v₂ < u ∨ v₁ < v₂)`, contradicting `v₁ < v₂`!
            -- **BOOM!! EVERY VERTEX APPEARS AT MOST ONCE IN A `isCyclicPredFace`!!**
            have huniq_vert : ∀ p ∈ orbitSet M.φ d₀, ∀ q ∈ orbitSet M.φ d₀, p.1.1 = q.1.1 → p = q := by
              intro p hp q hq hpq
              by_contra hne_pq
              have hne_none_p := hf_no_none p hp
              cases hp1 : p.1.1 with
              | none => exact hne_none_p hp1
              | some u0 =>
                have hq1 : q.1.1 = some u0 := hpq.symm.trans hp1
                have hp2_ne : p.1.2 ≠ none := by
                  have hφp : M.φ p ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr ((mem_orbitSet.mp hp).trans ⟨1, rfl⟩)
                  exact (M.φ_fst p) ▸ hf_no_none (M.φ p) hφp
                have hq2_ne : q.1.2 ≠ none := by
                  have hφq : M.φ q ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr ((mem_orbitSet.mp hq).trans ⟨1, rfl⟩)
                  exact (M.φ_fst q) ▸ hf_no_none (M.φ q) hφq
                cases hp2 : p.1.2 with
                | none => exact hp2_ne hp2
                | some v1 =>
                  cases hq2 : q.1.2 with
                  | none => exact hq2_ne hq2
                  | some v2 =>
                    have hv12 : v1 ≠ v2 := fun h => hne_pq (Subtype.ext (Prod.ext hpq (hp2.trans (h ▸ hq2.symm))))
                    have hne_u1 : u0 ≠ v1 := fun h => H.ne_of_adj p.2 (hp1.trans ((congrArg some h).trans hp2.symm))
                    have hne_u2 : u0 ≠ v2 := fun h => H.ne_of_adj q.2 (hq1.trans ((congrArg some h).trans hq2.symm))
                    have hφp : M.φ p ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr ((mem_orbitSet.mp hp).trans ⟨1, rfl⟩)
                    have hφq : M.φ q ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr ((mem_orbitSet.mp hq).trans ⟨1, rfl⟩)
                    have hpred_p := hf_pred p hp (M.φ q) hφq u0 v1 v2 (Prod.ext hp1 hp2) ((M.φ_fst q).trans hq2)
                    have hpred_q := hf_pred q hq (M.φ p) hφp u0 v2 v1 (Prod.ext hq1 hq2) ((M.φ_fst p).trans hp2)
                    have h1 : v1.1 ≠ v2.1 := fun h => hv12 (Fin.ext h)
                    have h2 : u0.1 ≠ v1.1 := fun h => hne_u1 (Fin.ext h)
                    have h3 : u0.1 ≠ v2.1 := fun h => hne_u2 (Fin.ext h)
                    omega
            have hua_strict : a'.1 < u.1 := by
              by_contra hle
              have heq_ua : u = a' := Fin.ext (by omega)
              have heq_d1 : (M.φ ^ r) d₂ = d₁ := huniq_vert _ hd_in d₁ hd₁ (hu_fst.trans (heq_ua ▸ hd₁_fst.symm))
              exact havoid r (Nat.lt_succ_self r) heq_d1
            have hpred_a := hf_pred _ hd_in d₁ hd₁ u v a' hpair hd₁_fst
            have hne_uv_val : u.1 ≠ v.1 := fun h => hne_uv (Fin.ext h)
            refine ⟨v, rfl, ?_, ?_⟩ <;> omega
      -- Similarly for `f₂`: walking `M.φ` from `d₁` (at `a'`) to `d₂` (at `b'`) stays in `[0, a'] ∪ [b', n-1]`!
      have hwalk_f2_range : ∀ (t : ℕ),
          (∀ j < t, (M.φ ^ j) d₁ ≠ d₂) →
          ∃ u : Fin n, ((M.φ ^ t) d₁).1.1 = some u ∧ (u.1 ≤ a'.1 ∨ b'.1 ≤ u.1) := by
        intro t
        induction t with
        | zero => intro _; exact ⟨a', hd₁_fst, Or.inl le_rfl⟩
        | succ r ihr =>
          intro havoid
          obtain ⟨u, hu_fst, hu_out⟩ := ihr (fun j hj => havoid j (by omega))
          have hd_in : (M.φ ^ r) d₁ ∈ orbitSet M.φ d₀ :=
            mem_orbitSet.mpr ((mem_orbitSet.mp hd₁).trans ⟨(r : ℤ), by rw [zpow_natCast]⟩)
          have hnext_in : (M.φ ^ (r + 1)) d₁ ∈ orbitSet M.φ d₀ :=
            mem_orbitSet.mpr ((mem_orbitSet.mp hd₁).trans ⟨((r + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
          have hne_none : ((M.φ ^ (r + 1)) d₁).1.1 ≠ none := hf_no_none _ hnext_in
          cases hnext_eq : ((M.φ ^ (r + 1)) d₁).1.1 with
          | none => exact (hne_none hnext_eq).elim
          | some v =>
            have hstep_snd : ((M.φ ^ r) d₁).1.2 = some v := by
              have := M.φ_fst ((M.φ ^ r) d₁)
              rw [← Perm.mul_apply, ← pow_succ'] at this
              exact this.symm.trans hnext_eq
            have hpair : ((M.φ ^ r) d₁).1 = (some u, some v) := Prod.ext hu_fst hstep_snd
            have hne_uv : u ≠ v := fun h => H.ne_of_adj ((M.φ ^ r) d₁).2 (by rw [hu_fst, hstep_snd, h])
            have huniq_vert : ∀ p ∈ orbitSet M.φ d₀, ∀ q ∈ orbitSet M.φ d₀, p.1.1 = q.1.1 → p = q := by
              intro p hp q hq hpq
              by_contra hne_pq
              cases hp1 : p.1.1 with
              | none => exact hf_no_none p hp hp1
              | some u0 =>
                have hq1 : q.1.1 = some u0 := hpq.symm.trans hp1
                have hp2_ne : p.1.2 ≠ none := by
                  have hφp : M.φ p ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr ((mem_orbitSet.mp hp).trans ⟨1, rfl⟩)
                  exact (M.φ_fst p) ▸ hf_no_none (M.φ p) hφp
                have hq2_ne : q.1.2 ≠ none := by
                  have hφq : M.φ q ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr ((mem_orbitSet.mp hq).trans ⟨1, rfl⟩)
                  exact (M.φ_fst q) ▸ hf_no_none (M.φ q) hφq
                cases hp2 : p.1.2 with
                | none => exact hp2_ne hp2
                | some v1 =>
                  cases hq2 : q.1.2 with
                  | none => exact hq2_ne hq2
                  | some v2 =>
                    have hv12 : v1 ≠ v2 := fun h => hne_pq (Subtype.ext (Prod.ext hpq (hp2.trans (h ▸ hq2.symm))))
                    have hne_u1 : u0 ≠ v1 := fun h => H.ne_of_adj p.2 (hp1.trans ((congrArg some h).trans hp2.symm))
                    have hne_u2 : u0 ≠ v2 := fun h => H.ne_of_adj q.2 (hq1.trans ((congrArg some h).trans hq2.symm))
                    have hφp : M.φ p ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr ((mem_orbitSet.mp hp).trans ⟨1, rfl⟩)
                    have hφq : M.φ q ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr ((mem_orbitSet.mp hq).trans ⟨1, rfl⟩)
                    have hpred_p := hf_pred p hp (M.φ q) hφq u0 v1 v2 (Prod.ext hp1 hp2) ((M.φ_fst q).trans hq2)
                    have hpred_q := hf_pred q hq (M.φ p) hφp u0 v2 v1 (Prod.ext hq1 hq2) ((M.φ_fst p).trans hp2)
                    have h1 : v1.1 ≠ v2.1 := fun h => hv12 (Fin.ext h)
                    have h2 : u0.1 ≠ v1.1 := fun h => hne_u1 (Fin.ext h)
                    have h3 : u0.1 ≠ v2.1 := fun h => hne_u2 (Fin.ext h)
                    omega
            have hne_ub : u ≠ b' := fun heq =>
              havoid r (Nat.lt_succ_self r) (huniq_vert _ hd_in d₂ hd₂ (hu_fst.trans (heq ▸ hd₂_fst.symm)))
            have hpred_b := hf_pred _ hd_in d₂ hd₂ u v b' hpair hd₂_fst
            have hpred_a := hf_pred _ hd_in d₁ hd₁ u v a' hpair hd₁_fst
            have hne_uv_val : u.1 ≠ v.1 := fun h => hne_uv (Fin.ext h)
            have hne_ub_val : u.1 ≠ b'.1 := fun h => hne_ub (Fin.ext h)
            refine ⟨v, rfl, ?_⟩
            rcases hu_out with hua | hub <;> omega
      -- Now prove `isCyclicPredFace` for `f₁` and `f₂`, AND that any old dart `y ∈ orbitSet M.φ d₀` lies in `f₁` (if `a' < y < b'`),
      -- `f₂` (if `y < a' ∨ b' < y`), or BOTH (`y = a'` or `y = b'`)!
      -- Minimal steps `m1 > 0` with `(M.φ ^ m1) d₂ = d₁` and `m2 > 0` with `(M.φ ^ m2) d₁ = d₂`
      have hpos1 : ∃ s : ℕ, 0 < s ∧ (M.φ ^ s) d₂ = d₁ := by
        obtain ⟨s, hs⟩ := hsame_12.symm.exists_nat_pow_eq
        cases s with | zero => exact (hd_ne hs.symm).elim | succ s' => exact ⟨s' + 1, Nat.succ_pos _, hs⟩
      have hpos2 : ∃ s : ℕ, 0 < s ∧ (M.φ ^ s) d₁ = d₂ := by
        obtain ⟨s, hs⟩ := hsame_12.exists_nat_pow_eq
        cases s with | zero => exact (hd_ne hs).elim | succ s' => exact ⟨s' + 1, Nat.succ_pos _, hs⟩
      let m1 := Nat.find hpos1; have hm1 : 0 < m1 ∧ (M.φ ^ m1) d₂ = d₁ := Nat.find_spec hpos1
      let m2 := Nat.find hpos2; have hm2 : 0 < m2 ∧ (M.φ ^ m2) d₁ = d₂ := Nat.find_spec hpos2
      have hm1_min : ∀ i, 0 < i → i < m1 → (M.φ ^ i) d₂ ≠ d₁ := fun i h1 h2 h => Nat.find_min hpos1 h2 ⟨h1, h⟩
      have hm1_no2 : ∀ i, 0 < i → i < m1 → (M.φ ^ i) d₂ ≠ d₂ := fun i h1 h2 h => by
        have : (M.φ ^ (m1 - i)) d₂ = d₁ := by
          have := hm1.2; rw [show m1 = (m1 - i) + i by omega, pow_add, Perm.mul_apply, h] at this; exact this
        exact Nat.find_min hpos1 (by omega : m1 - i < m1) ⟨by omega, this⟩
      have hm2_min : ∀ i, 0 < i → i < m2 → (M.φ ^ i) d₁ ≠ d₂ := fun i h1 h2 h => Nat.find_min hpos2 h2 ⟨h1, h⟩
      have hm2_no1 : ∀ i, 0 < i → i < m2 → (M.φ ^ i) d₁ ≠ d₁ := fun i h1 h2 h => by
        have : (M.φ ^ (m2 - i)) d₁ = d₂ := by
          have := hm2.2; rw [show m2 = (m2 - i) + i by omega, pow_add, Perm.mul_apply, h] at this; exact this
        exact Nat.find_min hpos2 (by omega : m2 - i < m2) ⟨by omega, this⟩
      -- Explicit orbits of `Sum.inr false` and `Sum.inr true` in `M_sum.φ`:
      have horb_f1_pow : ∀ k : ℕ, 1 ≤ k → k ≤ m1 →
          (M_sum.φ ^ k) (Sum.inr false) = Sum.inl ((M.φ ^ (k - 1)) d₂) := by
        intro k hk1 hkm
        induction k with
        | zero => omega
        | succ r ihr =>
          cases r with
          | zero => simpa using hφ_sum_f
          | succ r' =>
            rw [pow_succ', Perm.mul_apply, ihr (by omega) (by omega), hφ_sum_old]
            simp only [Nat.add_sub_cancel]
            have hst : M.φ ((M.φ ^ r') d₂) = (M.φ ^ (r' + 1)) d₂ := by rw [pow_succ', Perm.mul_apply]
            rw [hst]
            simp [hm1_min (r' + 1) (by omega) (by omega), hm1_no2 (r' + 1) (by omega) (by omega)]
      have horb_f1_per : (M_sum.φ ^ (m1 + 1)) (Sum.inr false) = Sum.inr false := by
        rw [pow_succ', Perm.mul_apply, horb_f1_pow m1 hm1.1 le_rfl, hφ_sum_old]
        have hst : M.φ ((M.φ ^ (m1 - 1)) d₂) = (M.φ ^ m1) d₂ := by
          rw [← Perm.mul_apply, ← pow_succ', show m1 - 1 + 1 = m1 by omega]
        rw [hst, hm1.2]; simp
      have horb_f2_pow : ∀ k : ℕ, 1 ≤ k → k ≤ m2 →
          (M_sum.φ ^ k) (Sum.inr true) = Sum.inl ((M.φ ^ (k - 1)) d₁) := by
        intro k hk1 hkm
        induction k with
        | zero => omega
        | succ r ihr =>
          cases r with
          | zero => simpa using hφ_sum_t
          | succ r' =>
            rw [pow_succ', Perm.mul_apply, ihr (by omega) (by omega), hφ_sum_old]
            simp only [Nat.add_sub_cancel]
            have hst : M.φ ((M.φ ^ r') d₁) = (M.φ ^ (r' + 1)) d₁ := by rw [pow_succ', Perm.mul_apply]
            rw [hst]
            simp [hm2_no1 (r' + 1) (by omega) (by omega), hm2_min (r' + 1) (by omega) (by omega)]
      have horb_f2_per : (M_sum.φ ^ (m2 + 1)) (Sum.inr true) = Sum.inr true := by
        rw [pow_succ', Perm.mul_apply, horb_f2_pow m2 hm2.1 le_rfl, hφ_sum_old]
        have hst : M.φ ((M.φ ^ (m2 - 1)) d₁) = (M.φ ^ m2) d₁ := by
          rw [← Perm.mul_apply, ← pow_succ', show m2 - 1 + 1 = m2 by omega]
        rw [hst, hm2.2]; simp [hd_ne.symm]
      -- Characterize membership in `f₁ = orbitSet M'.φ (e (Sum.inr false))` and `f₂ = orbitSet M'.φ (e (Sum.inr true))`:
      have hmem_f1 : ∀ d : GraphDart H', d ∈ orbitSet M'.φ (e (Sum.inr false)) ↔
          d = e (Sum.inr false) ∨ ∃ r < m1, d = e (Sum.inl ((M.φ ^ r) d₂)) := by
        intro d
        rw [mem_orbitSet, ← Equiv.apply_symm_apply e d, ← hlift_sc]
        constructor
        · intro hsc
          obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
          have hmod : (M_sum.φ ^ t) (Sum.inr false) = (M_sum.φ ^ (t % (m1 + 1))) (Sum.inr false) := by
            have hdiv := Nat.div_add_mod t (m1 + 1)
            conv_lhs => rw [← hdiv, add_comm, pow_add]
            rw [Perm.mul_apply]
            have hmul : ∀ q : ℕ, (M_sum.φ ^ ((m1 + 1) * q)) (Sum.inr false) = Sum.inr false := by
              intro q; induction q with | zero => simp | succ q' ihq => rw [Nat.mul_succ, pow_add, Perm.mul_apply, horb_f1_per, ihq]
            rw [hmul]
          rw [hmod] at ht
          have hrem : t % (m1 + 1) < m1 + 1 := Nat.mod_lt t (by omega)
          by_cases h0 : t % (m1 + 1) = 0
          · left; rw [h0] at ht; simp only [pow_zero, Perm.one_apply] at ht; rw [← ht]
          · right; refine ⟨t % (m1 + 1) - 1, by omega, ?_⟩
            rw [horb_f1_pow (t % (m1 + 1)) (by omega) (by omega)] at ht
            rw [← ht]
        · rintro (h | ⟨r, hr, h⟩)
          · rw [e.injective h]
          · rw [e.injective h]
            refine ⟨((r + 1 : ℕ) : ℤ), ?_⟩
            rw [zpow_natCast, horb_f1_pow (r + 1) (by omega) (by omega)]
            simp
      have hmem_f2 : ∀ d : GraphDart H', d ∈ orbitSet M'.φ (e (Sum.inr true)) ↔
          d = e (Sum.inr true) ∨ ∃ r < m2, d = e (Sum.inl ((M.φ ^ r) d₁)) := by
        intro d
        rw [mem_orbitSet, ← Equiv.apply_symm_apply e d, ← hlift_sc]
        constructor
        · intro hsc
          obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
          have hmod : (M_sum.φ ^ t) (Sum.inr true) = (M_sum.φ ^ (t % (m2 + 1))) (Sum.inr true) := by
            have hdiv := Nat.div_add_mod t (m2 + 1)
            conv_lhs => rw [← hdiv, add_comm, pow_add]
            rw [Perm.mul_apply]
            have hmul : ∀ q : ℕ, (M_sum.φ ^ ((m2 + 1) * q)) (Sum.inr true) = Sum.inr true := by
              intro q; induction q with | zero => simp | succ q' ihq => rw [Nat.mul_succ, pow_add, Perm.mul_apply, horb_f2_per, ihq]
            rw [hmul]
          rw [hmod] at ht
          have hrem : t % (m2 + 1) < m2 + 1 := Nat.mod_lt t (by omega)
          by_cases h0 : t % (m2 + 1) = 0
          · left; rw [h0] at ht; simp only [pow_zero, Perm.one_apply] at ht; rw [← ht]
          · right; refine ⟨t % (m2 + 1) - 1, by omega, ?_⟩
            rw [horb_f2_pow (t % (m2 + 1)) (by omega) (by omega)] at ht
            rw [← ht]
        · rintro (h | ⟨r, hr, h⟩)
          · rw [e.injective h]
          · rw [e.injective h]
            refine ⟨((r + 1 : ℕ) : ℤ), ?_⟩
            rw [zpow_natCast, horb_f2_pow (r + 1) (by omega) (by omega)]
            simp
      -- Prove `isCyclicPredFace` for `f₁` and `f₂`!
      have hf1_valid : isCyclicPredFace H' M' (orbitSet M'.φ (e (Sum.inr false))) := by
        refine ⟨e (Sum.inr false), rfl, ?_, ?_⟩
        · intro d hd
          rcases (hmem_f1 d).mp hd with rfl | ⟨r, _, rfl⟩
          · simp [e, addEdgeDartEquiv]
          · exact hf_no_none _ (mem_orbitSet.mpr ((mem_orbitSet.mp hd₂).trans ⟨(r : ℤ), by rw [zpow_natCast]⟩))
        · intro d hd x hx u v w hduv hxw
          -- Every `w` on `f₁` satisfies `a' ≤ w ≤ b'`!
          have hw_range : a'.1 ≤ w.1 ∧ w.1 ≤ b'.1 := by
            rcases (hmem_f1 x).mp hx with rfl | ⟨r, hr, rfl⟩
            · have : w = a' := Option.some.inj hxw.symm; subst this; exact ⟨le_rfl, le_of_lt hab_lt⟩
            · obtain ⟨u0, hu0, h1, h2⟩ := hwalk_f1_range r (fun j hj => by
                by_cases hj0 : j = 0
                · subst hj0; simpa using hd_ne.symm
                · exact hm1_min j (by omega) (by omega))
              have : u0 = w := Option.some.inj (hu0.symm.trans hxw)
              subst this; exact ⟨h1, h2⟩
          rcases (hmem_f1 d).mp hd with rfl | ⟨r, hr, rfl⟩
          · -- `d = (some a', some b')`! Since `a' < b'` and `a' ≤ w ≤ b'`, `¬ (w < a' ∨ b' < w)`!
            have hua : u = a' := Option.some.inj (Prod.mk.inj hduv).1.symm
            have hvb : v = b' := Option.some.inj (Prod.mk.inj hduv).2.symm
            subst hua; subst hvb; constructor <;> omega
          · -- `d = e (inl ((M.φ ^ r) d₂))`: inherits `hf_pred` directly from `orbitSet M.φ d₀`!
            have hd_old : (M.φ ^ r) d₂ ∈ orbitSet M.φ d₀ :=
              mem_orbitSet.mpr ((mem_orbitSet.mp hd₂).trans ⟨(r : ℤ), by rw [zpow_natCast]⟩)
            rcases (hmem_f1 x).mp hx with rfl | ⟨s, _, rfl⟩
            · have hwa : w = a' := Option.some.inj hxw.symm
              subst hwa; exact hf_pred _ hd_old d₁ hd₁ u v a' hduv hd₁_fst
            · have hx_old : (M.φ ^ s) d₂ ∈ orbitSet M.φ d₀ :=
                mem_orbitSet.mpr ((mem_orbitSet.mp hd₂).trans ⟨(s : ℤ), by rw [zpow_natCast]⟩)
              exact hf_pred _ hd_old _ hx_old u v w hduv hxw
      have hf2_valid : isCyclicPredFace H' M' (orbitSet M'.φ (e (Sum.inr true))) := by
        refine ⟨e (Sum.inr true), rfl, ?_, ?_⟩
        · intro d hd
          rcases (hmem_f2 d).mp hd with rfl | ⟨r, _, rfl⟩
          · simp [e, addEdgeDartEquiv]
          · exact hf_no_none _ (mem_orbitSet.mpr ((mem_orbitSet.mp hd₁).trans ⟨(r : ℤ), by rw [zpow_natCast]⟩))
        · intro d hd x hx u v w hduv hxw
          have hw_range : w.1 ≤ a'.1 ∨ b'.1 ≤ w.1 := by
            rcases (hmem_f2 x).mp hx with rfl | ⟨r, hr, rfl⟩
            · have : w = b' := Option.some.inj hxw.symm; subst this; exact Or.inr le_rfl
            · obtain ⟨u0, hu0, h1⟩ := hwalk_f2_range r (fun j hj => by
                by_cases hj0 : j = 0
                · subst hj0; simpa using hd_ne
                · exact hm2_min j (by omega) (by omega))
              have : u0 = w := Option.some.inj (hu0.symm.trans hxw)
              subst this; exact h1
          rcases (hmem_f2 d).mp hd with rfl | ⟨r, hr, rfl⟩
          · -- `d = (some b', some a')`! Since `a' < b'` and `w ≤ a' ∨ b' ≤ w`, `¬ (a' < w ∧ w < b')`!
            have hub : u = b' := Option.some.inj (Prod.mk.inj hduv).1.symm
            have hva : v = a' := Option.some.inj (Prod.mk.inj hduv).2.symm
            subst hub; subst hva; constructor <;> omega
          · have hd_old : (M.φ ^ r) d₁ ∈ orbitSet M.φ d₀ :=
              mem_orbitSet.mpr ((mem_orbitSet.mp hd₁).trans ⟨(r : ℤ), by rw [zpow_natCast]⟩)
            rcases (hmem_f2 x).mp hx with rfl | ⟨s, _, rfl⟩
            · have hwb : w = b' := Option.some.inj hxw.symm
              subst hwb; exact hf_pred _ hd_old d₂ hd₂ u v b' hduv hd₂_fst
            · have hx_old : (M.φ ^ s) d₁ ∈ orbitSet M.φ d₀ :=
                mem_orbitSet.mpr ((mem_orbitSet.mp hd₁).trans ⟨(s : ℤ), by rw [zpow_natCast]⟩)
              exact hf_pred _ hd_old _ hx_old u v w hduv hxw
      -- Now verify the invariant for ANY remaining chord `(c, d)` of `G_fin \ H'`!
      intro c d hcd_G hcd_notH'
      have hcd_notH : ¬ H.Adj (some c) (some d) := fun h => hcd_notH' (le_addEdge H _ _ h)
      obtain ⟨f_cd, ⟨d_cd, rfl, hfcd_no_none, hfcd_pred⟩, ⟨dc, hdc, hdc_fst⟩, ⟨dd, hdd, hdd_fst⟩⟩ :=
        hinv c d hcd_G hcd_notH
      by_cases hsame_face : M.φ.SameCycle d₀ d_cd
      · -- `(c, d)` was inside the SPLIT face `orbitSet M.φ d₀`!
        have hdc0 : dc ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr (hsame_face.trans (mem_orbitSet.mp hdc))
        have hdd0 : dd ∈ orbitSet M.φ d₀ := mem_orbitSet.mpr (hsame_face.trans (mem_orbitSet.mp hdd))
        -- Every dart `z ∈ orbitSet M.φ d₀` belongs to `f₁` (if `z = (M.φ ^ r) d₂`, `r < m1`) OR `f₂` (if `z = (M.φ ^ r) d₁`, `r < m2`)!
        have hsplit_dart : ∀ z ∈ orbitSet M.φ d₀,
            (e (Sum.inl z) ∈ orbitSet M'.φ (e (Sum.inr false)) ∧
              (∀ w : Fin n, z.1.1 = some w → a'.1 ≤ w.1 ∧ w.1 ≤ b'.1)) ∨
            (e (Sum.inl z) ∈ orbitSet M'.φ (e (Sum.inr true)) ∧
              (∀ w : Fin n, z.1.1 = some w → w.1 ≤ a'.1 ∨ b'.1 ≤ w.1)) := by
          intro z hz
          -- Express `z = (M.φ ^ t) d₂` with `t < m1 + m2`!
          have hper : (M.φ ^ (m1 + m2)) d₂ = d₂ := by
            rw [add_comm, pow_add, Perm.mul_apply, hm1.2, hm2.2]
          have hz_sc : M.φ.SameCycle d₂ z := (mem_orbitSet.mp hd₂).symm.trans (mem_orbitSet.mp hz)
          obtain ⟨t, ht⟩ := hz_sc.exists_nat_pow_eq
          have hmod : (M.φ ^ t) d₂ = (M.φ ^ (t % (m1 + m2))) d₂ := by
            have hdiv := Nat.div_add_mod t (m1 + m2)
            conv_lhs => rw [← hdiv, add_comm, pow_add]
            rw [Perm.mul_apply]
            have hmul : ∀ q : ℕ, (M.φ ^ ((m1 + m2) * q)) d₂ = d₂ := by
              intro q; induction q with | zero => simp | succ q' ihq => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ihq]
            rw [hmul]
          rw [hmod] at ht
          set r := t % (m1 + m2)
          have hr : r < m1 + m2 := Nat.mod_lt t (by omega)
          by_cases hlt : r < m1
          · left
            refine ⟨(hmem_f1 _).mpr (Or.inr ⟨r, hlt, by rw [ht]⟩), fun w hw => ?_⟩
            obtain ⟨u0, hu0, h1, h2⟩ := hwalk_f1_range r (fun j hj => by
              by_cases hj0 : j = 0
              · subst hj0; simpa using hd_ne.symm
              · exact hm1_min j (by omega) (by omega))
            have : u0 = w := Option.some.inj (hu0.symm.trans (ht.symm ▸ hw))
            subst this; exact ⟨h1, h2⟩
          · right
            have hge : m1 ≤ r := by omega
            have hshift : (M.φ ^ (r - m1)) d₁ = z := by
              rw [← hm1.2, ← Perm.mul_apply, ← pow_add, show r - m1 + m1 = r by omega, ht]
            refine ⟨(hmem_f2 _).mpr (Or.inr ⟨r - m1, by omega, by rw [hshift]⟩), fun w hw => ?_⟩
            obtain ⟨u0, hu0, h1⟩ := hwalk_f2_range (r - m1) (fun j hj => by
              by_cases hj0 : j = 0
              · subst hj0; simpa using hd_ne
              · exact hm2_min j (by omega) (by omega))
            have : u0 = w := Option.some.inj (hu0.symm.trans (hshift.symm ▸ hw))
            subst this; exact h1
        -- Both `a'` and `b'` appear in BOTH `f₁` and `f₂`!
        have ha'_f1 : ∃ d ∈ orbitSet M'.φ (e (Sum.inr false)), d.1.1 = some a' :=
          ⟨e (Sum.inr false), mem_orbitSet_self _ _, rfl⟩
        have hb'_f1 : ∃ d ∈ orbitSet M'.φ (e (Sum.inr false)), d.1.1 = some b' :=
          ⟨e (Sum.inl d₂), (hmem_f1 _).mpr (Or.inr ⟨0, hm1.1, by simp⟩), hd₂_fst⟩
        have ha'_f2 : ∃ d ∈ orbitSet M'.φ (e (Sum.inr true)), d.1.1 = some a' :=
          ⟨e (Sum.inl d₁), (hmem_f2 _).mpr (Or.inr ⟨0, hm2.1, by simp⟩), hd₁_fst⟩
        have hb'_f2 : ∃ d ∈ orbitSet M'.φ (e (Sum.inr true)), d.1.1 = some b' :=
          ⟨e (Sum.inr true), mem_orbitSet_self _ _, rfl⟩
        -- Because `¬ Crosses a' b' c d`, `c` and `d` CANNOT be strictly separated by `{a', b'}`!
        have hnc_cd := hnc_fin a' b' c d hab_G hcd_G
        rcases hsplit_dart dc hdc0 with ⟨hc1, hcr1⟩ | ⟨hc2, hcr2⟩ <;>
        rcases hsplit_dart dd hdd0 with ⟨hd1, hdr1⟩ | ⟨hd2, hdr2⟩
        · exact ⟨_, hf1_valid, ⟨_, hc1, hdc_fst⟩, ⟨_, hd1, hdd_fst⟩⟩
        · -- `c ∈ [a', b']` and `d ∈ [0, a'] ∪ [b', n-1]`
          have hcr := hcr1 c hdc_fst; have hdr := hdr2 d hdd_fst
          by_cases hca : c = a'
          · subst hca; exact ⟨_, hf2_valid, ha'_f2, ⟨_, hd2, hdd_fst⟩⟩
          · by_cases hcb : c = b'
            · subst hcb; exact ⟨_, hf2_valid, hb'_f2, ⟨_, hd2, hdd_fst⟩⟩
            · by_cases hda : d = a'
              · subst hda; exact ⟨_, hf1_valid, ⟨_, hc1, hdc_fst⟩, ha'_f1⟩
              · by_cases hdb : d = b'
                · subst hdb; exact ⟨_, hf1_valid, ⟨_, hc1, hdc_fst⟩, hb'_f1⟩
                · -- Strictly separated: `a' < c < b'` and `(d < a' ∨ b' < d)` → `Crosses a' b' c d`!
                  exfalso; apply hnc_cd
                  have hca' : c.1 ≠ a'.1 := fun h => hca (Fin.ext h)
                  have hcb' : c.1 ≠ b'.1 := fun h => hcb (Fin.ext h)
                  have hda' : d.1 ≠ a'.1 := fun h => hda (Fin.ext h)
                  have hdb' : d.1 ≠ b'.1 := fun h => hdb (Fin.ext h)
                  rcases hdr with hda_le | hdb_le
                  · rw [crosses_symm_right, crosses_of_lt hab_lt (by omega : d.1 < c.1)]
                    right; omega
                  · rw [crosses_of_lt hab_lt (by omega : c.1 < d.1)]
                    left; omega
        · -- `c ∈ [0, a'] ∪ [b', n-1]` and `d ∈ [a', b']`
          have hcr := hcr2 c hdc_fst; have hdr := hdr1 d hdd_fst
          by_cases hca : c = a'
          · subst hca; exact ⟨_, hf1_valid, ha'_f1, ⟨_, hd1, hdd_fst⟩⟩
          · by_cases hcb : c = b'
            · subst hcb; exact ⟨_, hf1_valid, hb'_f1, ⟨_, hd1, hdd_fst⟩⟩
            · by_cases hda : d = a'
              · subst hda; exact ⟨_, hf2_valid, ⟨_, hc2, hdc_fst⟩, ha'_f2⟩
              · by_cases hdb : d = b'
                · subst hdb; exact ⟨_, hf2_valid, ⟨_, hc2, hdc_fst⟩, hb'_f2⟩
                · exfalso; apply hnc_cd
                  have hca' : c.1 ≠ a'.1 := fun h => hca (Fin.ext h)
                  have hcb' : c.1 ≠ b'.1 := fun h => hcb (Fin.ext h)
                  have hda' : d.1 ≠ a'.1 := fun h => hda (Fin.ext h)
                  have hdb' : d.1 ≠ b'.1 := fun h => hdb (Fin.ext h)
                  rcases hcr with hca_le | hcb_le
                  · rw [crosses_of_lt hab_lt (by omega : c.1 < d.1)]
                    right; omega
                  · rw [crosses_symm_right, crosses_of_lt hab_lt (by omega : d.1 < c.1)]
                    left; omega
        · exact ⟨_, hf2_valid, ⟨_, hc2, hdc_fst⟩, ⟨_, hd2, hdd_fst⟩⟩
      · -- `(c, d)` was in a COMPLETELY UNTOUCHED face `orbitSet M.φ d_cd`!
        have huntouched : ∀ y : GraphDart H, M.φ.SameCycle d_cd y →
            M_sum.φ (Sum.inl y) = Sum.inl (M.φ y) := fun y hy => by
          rw [hφ_sum_old y]
          have h1 : M.φ y ≠ d₁ := fun h => hsame_face
            ((mem_orbitSet.mp hd₁).trans (h ▸ (Perm.SameCycle.symm ⟨1, rfl⟩).trans hy.symm))
          have h2 : M.φ y ≠ d₂ := fun h => hsame_face
            ((mem_orbitSet.mp hd₂).trans (h ▸ (Perm.SameCycle.symm ⟨1, rfl⟩).trans hy.symm))
          simp [h1, h2]
        have horb_eq : orbitSet M'.φ (e (Sum.inl d_cd)) =
            (orbitSet M.φ d_cd).image (fun y => e (Sum.inl y)) := by
          ext z
          simp only [mem_orbitSet, Finset.mem_image]
          constructor
          · intro hz
            rw [← Equiv.apply_symm_apply e z, ← hlift_sc] at hz
            obtain ⟨t, ht⟩ := hz.exists_nat_pow_eq
            have hpow : ∀ r : ℕ, (M_sum.φ ^ r) (Sum.inl d_cd) = Sum.inl ((M.φ ^ r) d_cd) := by
              intro r; induction r with
              | zero => simp
              | succ s ihs =>
                rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihs]
                exact huntouched _ ⟨(s : ℤ), by rw [zpow_natCast]⟩
            rw [hpow t] at ht
            exact ⟨(M.φ ^ t) d_cd, ⟨(t : ℤ), by rw [zpow_natCast]⟩, by rw [ht, Equiv.apply_symm_apply]⟩
          · rintro ⟨y, hy, rfl⟩
            rw [← hlift_sc]
            obtain ⟨t, rfl⟩ := hy.exists_nat_pow_eq
            refine ⟨(t : ℤ), ?_⟩
            rw [zpow_natCast]
            clear hy
            induction t with
            | zero => simp
            | succ s ihs =>
              rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihs]
              exact huntouched _ ⟨(s : ℤ), by rw [zpow_natCast]⟩
        refine ⟨orbitSet M'.φ (e (Sum.inl d_cd)), ⟨e (Sum.inl d_cd), rfl, ?_, ?_⟩, ?_, ?_⟩
        · intro z hz
          rw [horb_eq] at hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact hfcd_no_none y hy
        · intro z hz x hx u v w hzuv hxw
          rw [horb_eq] at hz hx
          rcases Finset.mem_image.mp hz with ⟨y₁, hy₁, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨y₂, hy₂, rfl⟩
          exact hfcd_pred y₁ hy₁ y₂ hy₂ u v w hzuv hxw
        · exact ⟨e (Sum.inl dc), by rw [horb_eq]; exact Finset.mem_image_of_mem _ hdc, hdc_fst⟩
        · exact ⟨e (Sum.inl dd), by rw [horb_eq]; exact Finset.mem_image_of_mem _ hdd, hdd_fst⟩

/-- **Outerplanarity Characterization Theorem**:
A finite simple graph `G` is outerplanar (admits a non-crossing cyclic vertex ordering)
iff `apexGraph G` admits a genus-0 combinatorial embedding! -/
theorem isOuterplanar_iff_planar_apex (G : SimpleGraph V) :
    IsOuterplanar G ↔ IsPlanar (apexGraph G) :=
  ⟨isPlanar_apex_of_isOuterplanar, isOuterplanar_of_planar_apex⟩

end OuterplanarEquiv

end

end OuterplanarPartition
