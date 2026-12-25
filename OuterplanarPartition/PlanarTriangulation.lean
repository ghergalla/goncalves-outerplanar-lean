import OuterplanarPartition.CycleUnzip

/-!
# Planar Triangulations and Separating 3-Cycle Decomposition

This module formalizes `PlanarTriangulation V` on top of `CycleUnzip` and proves:
1. `PlanarTriangulation.innerFaces`, `mirror`, `shiftOuter`, `reorientOuter`.
2. `PlanarTriangulation.IsSeparating3Cycle` and `splitSeparatingTriangle` (splitting a triangulation
   along any separating 3-cycle into `T_ext` and `T_int`, both with strictly fewer edges and exact
   vertex / edge / inner-face partitions).
3. `triangulatePlanarMap`: every finite simple planar graph on `|V| ≥ 3` vertices embeds as a
   subgraph of a `PlanarTriangulation V` on `Finset.univ`.
-/

namespace OuterplanarPartition

open Equiv SimpleGraph

noncomputable section

section PlanarTriangulationDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple genus-0 planar triangulation on `verts : Finset V` with distinguished
CCW outer boundary `(outerA, outerB, outerC)` (so the outer face is the CW `φ`-orbit
`(outerA, outerC) ↦ (outerC, outerB) ↦ (outerB, outerA)`). -/
structure PlanarTriangulation (V : Type*) [Fintype V] [DecidableEq V] where
  verts : Finset V
  G : SimpleGraph V
  hsupp : SupportedOn G verts
  emb : GenusZeroMap G
  hact : GenusZeroMap.activeVerts G = verts
  hconn : ∀ u ∈ verts, ∀ v ∈ verts, G.Reachable u v
  htri : ∀ d : GraphDart G, (orbitSet emb.φ d).card = 3
  outerA : V
  outerB : V
  outerC : V
  houter_ab : G.Adj outerA outerB
  houter_bc : G.Adj outerB outerC
  houter_ca : G.Adj outerC outerA
  houter_φ : emb.φ ⟨(outerA, outerC), (G.adj_comm _ _).mp houter_ca⟩ =
             ⟨(outerC, outerB), (G.adj_comm _ _).mp houter_bc⟩

namespace PlanarTriangulation

variable (T : PlanarTriangulation V)

/-- Number of undirected edges of `T`. -/
def numEdges : ℕ := by classical exact T.G.edgeFinset.card

/-- The canonical dart `(outerA, outerC)` on the CW outer face of `T`. -/
def outerFaceDart : GraphDart T.G :=
  ⟨(T.outerA, T.outerC), (T.G.adj_comm _ _).mp T.houter_ca⟩

/-- The dart `(outerC, outerB)` on the CW outer face of `T`. -/
def outerFaceDartCB : GraphDart T.G :=
  ⟨(T.outerC, T.outerB), (T.G.adj_comm _ _).mp T.houter_bc⟩

/-- The dart `(outerB, outerA)` on the CW outer face of `T`. -/
def outerFaceDartBA : GraphDart T.G :=
  ⟨(T.outerB, T.outerA), (T.G.adj_comm _ _).mp T.houter_ab⟩

/-- The CW outer face `φ`-orbit of `T`. -/
def outerFaceOrbit : Finset (GraphDart T.G) :=
  orbitSet T.emb.φ T.outerFaceDart

lemma outer_ne_ab : T.outerA ≠ T.outerB := T.G.ne_of_adj T.houter_ab
lemma outer_ne_bc : T.outerB ≠ T.outerC := T.G.ne_of_adj T.houter_bc
lemma outer_ne_ca : T.outerC ≠ T.outerA := T.G.ne_of_adj T.houter_ca

lemma outerA_mem : T.outerA ∈ T.verts := (T.hsupp T.houter_ab).1
lemma outerB_mem : T.outerB ∈ T.verts := (T.hsupp T.houter_ab).2
lemma outerC_mem : T.outerC ∈ T.verts := (T.hsupp T.houter_bc).2

lemma hconn_active : ∀ u ∈ GenusZeroMap.activeVerts T.G, ∀ v ∈ GenusZeroMap.activeVerts T.G,
    T.G.Reachable u v := by
  rw [T.hact]; exact T.hconn

lemma outer_φ_ac :
    T.emb.φ T.outerFaceDart = T.outerFaceDartCB := T.houter_φ

lemma outer_φ_cb :
    T.emb.φ T.outerFaceDartCB = T.outerFaceDartBA := by
  have hp := T.emb.triFace_props T.outerFaceDart (T.htri _)
  have h2 := hp.2.2.2.2.2.2.2.1
  rw [T.outer_φ_ac] at h2
  exact Subtype.ext h2

lemma outer_φ_ba :
    T.emb.φ T.outerFaceDartBA = T.outerFaceDart := by
  have hcube := T.emb.φ_cube_eq_self T.outerFaceDart (T.htri _)
  rw [← T.outer_φ_cb, ← T.outer_φ_ac]
  exact hcube

lemma outerFaceOrbit_eq :
    T.outerFaceOrbit = {T.outerFaceDart, T.outerFaceDartCB, T.outerFaceDartBA} := by
  rw [outerFaceOrbit, T.emb.orbitSet_eq_triple T.outerFaceDart (T.htri _), T.outer_φ_ac, T.outer_φ_cb]

lemma outerFaceOrbit_mem_iff (d : GraphDart T.G) :
    d ∈ T.outerFaceOrbit ↔
      d = T.outerFaceDart ∨ d = T.outerFaceDartCB ∨ d = T.outerFaceDartBA := by
  rw [T.outerFaceOrbit_eq]; simp

/-- The triangle `Tri V` of the outer face `{outerA, outerB, outerC}`. -/
def outerTri : Tri V :=
  mkTri T.outer_ne_ab T.outer_ne_ca.symm T.outer_ne_bc

lemma outerTri_eq_triOfFaceDart :
    T.emb.triOfFaceDart T.outerFaceDart (T.htri _) = T.outerTri := by
  apply Subtype.ext
  rw [T.emb.triOfFaceDart_eq_mkTri, T.outer_φ_ac]
  change ({T.outerA, T.outerC, T.outerB} : Finset V) = {T.outerA, T.outerB, T.outerC}
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Inner faces of `T`: all `Tri V` arising from `φ`-orbits other than `T.outerFaceOrbit`. -/
def innerFaces : Finset (Tri V) := by
  classical
  exact (Finset.univ.filter (fun d : GraphDart T.G => ¬ T.emb.φ.SameCycle T.outerFaceDart d)).image
    (fun d => T.emb.triOfFaceDart d (T.htri d))

lemma mem_innerFaces_iff (t : Tri V) :
    t ∈ T.innerFaces ↔
      ∃ d : GraphDart T.G, ¬ T.emb.φ.SameCycle T.outerFaceDart d ∧
        T.emb.triOfFaceDart d (T.htri d) = t := by
  classical
  simp only [innerFaces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

lemma innerFace_edges {t : Tri V} (ht : t ∈ T.innerFaces) :
    ∀ u ∈ t.1, ∀ v ∈ t.1, u ≠ v → T.G.Adj u v := by
  rcases (T.mem_innerFaces_iff t).mp ht with ⟨d, _, rfl⟩
  have hp := T.emb.triFace_props d (T.htri d)
  rw [T.emb.triOfFaceDart_eq_mkTri]
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (huv rfl).elim
  · exact hp.2.2.2.1
  · exact (T.G.adj_comm _ _).mp hp.2.2.2.2.2.1
  · exact (T.G.adj_comm _ _).mp hp.2.2.2.1
  · exact (huv rfl).elim
  · exact hp.2.2.2.2.1
  · exact hp.2.2.2.2.2.1
  · exact (T.G.adj_comm _ _).mp hp.2.2.2.2.1
  · exact (huv rfl).elim

lemma innerFace_subset_verts {t : Tri V} (ht : t ∈ T.innerFaces) : t.1 ⊆ T.verts := by
  intro u hu
  have hex : ∃ v ∈ t.1, v ≠ u := by
    have hpos : 0 < (t.1.erase u).card := by rw [Finset.card_erase_of_mem hu, t.2]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
  rcases hex with ⟨v, hv, hvu⟩
  exact (T.hsupp (T.innerFace_edges ht u hu v hv hvu.symm)).1

/-- A separating 3-cycle in `T`: a 3-cycle `(x, y, z)` in `T.G` whose vertex set `{x, y, z}` is
NOT the vertex set of any face of `T.emb`. -/
def IsSeparating3Cycle (x y z : V) : Prop :=
  T.G.Adj x y ∧ T.G.Adj y z ∧ T.G.Adj z x ∧
  ∀ d : GraphDart T.G, (T.emb.triOfFaceDart d (T.htri d)).1 ≠ {x, y, z}

/-- Cyclic shift of the outer face `(outerA, outerB, outerC) ↦ (outerB, outerC, outerA)`. -/
def shiftOuter : PlanarTriangulation V where
  verts := T.verts
  G := T.G
  hsupp := T.hsupp
  emb := T.emb
  hact := T.hact
  hconn := T.hconn
  htri := T.htri
  outerA := T.outerB
  outerB := T.outerC
  outerC := T.outerA
  houter_ab := T.houter_bc
  houter_bc := T.houter_ca
  houter_ca := T.houter_ab
  houter_φ := T.outer_φ_ba

lemma shiftOuter_innerFaces : T.shiftOuter.innerFaces = T.innerFaces := by
  have hsc : T.emb.φ.SameCycle T.outerFaceDart T.shiftOuter.outerFaceDart :=
    Perm.SameCycle.symm ⟨1, by exact T.outer_φ_ba⟩
  ext t
  simp only [mem_innerFaces_iff, shiftOuter]
  constructor <;> rintro ⟨d, hnd, rfl⟩
  · exact ⟨d, fun h => hnd (hsc.symm.trans h), rfl⟩
  · exact ⟨d, fun h => hnd (hsc.trans h), rfl⟩

/-- Mirror orientation of `T`: reverses `emb` and swaps `(outerA, outerB, outerC) ↦ (outerA, outerC, outerB)`. -/
def mirror : PlanarTriangulation V where
  verts := T.verts
  G := T.G
  hsupp := T.hsupp
  emb := T.emb.mirror
  hact := T.hact
  hconn := T.hconn
  htri d := by rw [T.emb.mirror_orbitSet_card]; exact T.htri _
  outerA := T.outerA
  outerB := T.outerC
  outerC := T.outerB
  houter_ab := (T.G.adj_comm _ _).mp T.houter_ca
  houter_bc := (T.G.adj_comm _ _).mp T.houter_bc
  houter_ca := (T.G.adj_comm _ _).mp T.houter_ab
  houter_φ := by
    let d0 : GraphDart T.G := ⟨(T.outerA, T.outerB), T.houter_ab⟩
    change T.emb.mirror.φ d0 = ⟨(T.outerB, T.outerC), T.houter_bc⟩
    rw [T.emb.mirror_φ_apply d0]
    have h1 : dartAlpha T.G d0 = T.outerFaceDartBA := rfl
    have h2 : T.emb.φ⁻¹ T.outerFaceDartBA = T.outerFaceDartCB := by
      apply T.emb.φ.injective
      have hi : T.emb.φ (T.emb.φ⁻¹ T.outerFaceDartBA) = T.outerFaceDartBA := Equiv.apply_symm_apply T.emb.φ _
      rw [hi, T.outer_φ_cb]
    rw [h1, h2]; rfl

lemma mirror_innerFaces : T.mirror.innerFaces = T.innerFaces := by
  let dM : GraphDart T.G := ⟨(T.outerA, T.outerB), T.houter_ab⟩
  have houter_eq : orbitSet T.emb.mirror.φ dM =
      (orbitSet T.emb.φ T.outerFaceDart).image (dartAlpha T.G) := by
    have h1 := T.emb.mirror_orbitSet_eq dM
    have h2 : dartAlpha T.G dM = ⟨(T.outerB, T.outerA), (T.G.adj_comm _ _).mp T.houter_ab⟩ := rfl
    rw [h1, h2]
    congr 1
    exact orbitSet_eq_iff.mpr ⟨1, by exact T.outer_φ_ba⟩
  have hsc_iff : ∀ d : GraphDart T.G,
      T.emb.mirror.φ.SameCycle dM d ↔
      T.emb.φ.SameCycle T.outerFaceDart (dartAlpha T.G d) := fun d => by
    have h1 : T.emb.mirror.φ.SameCycle dM d ↔ d ∈ orbitSet T.emb.mirror.φ dM := mem_orbitSet.symm
    rw [h1, houter_eq, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [dartAlpha_inv]; exact mem_orbitSet.mp hx
    · intro hd
      exact ⟨dartAlpha T.G d, mem_orbitSet.mpr hd, dartAlpha_inv T.G d⟩
  ext t
  simp only [mem_innerFaces_iff]
  constructor
  · rintro ⟨d, hnd, rfl⟩
    refine ⟨dartAlpha T.G d, fun h => hnd ((hsc_iff d).mpr h), ?_⟩
    apply Subtype.ext
    change (orbitSet T.emb.φ (dartAlpha T.G d)).image (fun e => e.1.1) =
      (orbitSet T.emb.mirror.φ d).image (fun e => e.1.1)
    exact (T.emb.mirror_faceVerts d).symm
  · rintro ⟨d, hnd, rfl⟩
    refine ⟨dartAlpha T.G d, fun h => hnd (by have := (hsc_iff (dartAlpha T.G d)).mp h; rwa [dartAlpha_inv] at this), ?_⟩
    apply Subtype.ext
    change (orbitSet T.emb.mirror.φ (dartAlpha T.G d)).image (fun e => e.1.1) =
      (orbitSet T.emb.φ d).image (fun e => e.1.1)
    rw [T.emb.mirror_faceVerts, dartAlpha_inv]

/-- Reorient `T` so that ANY permutation `(a', b', c')` of `{outerA, outerB, outerC}` becomes
its distinguished outer face `(outerA, outerB, outerC)`, preserving `verts, G, innerFaces, numEdges`. -/
def reorientOuter (a' b' c' : V)
    (hset : ({a', b', c'} : Finset V) = {T.outerA, T.outerB, T.outerC})
    (hab : a' ≠ b') (hac : a' ≠ c') (hbc : b' ≠ c') :
    { T' : PlanarTriangulation V //
      T'.verts = T.verts ∧ T'.G = T.G ∧ T'.innerFaces = T.innerFaces ∧
      T'.outerA = a' ∧ T'.outerB = b' ∧ T'.outerC = c' } := by
  have ha_mem : a' ∈ ({T.outerA, T.outerB, T.outerC} : Finset V) := hset ▸ by simp
  have hb_mem : b' ∈ ({T.outerA, T.outerB, T.outerC} : Finset V) := hset ▸ by simp
  have hc_mem : c' ∈ ({T.outerA, T.outerB, T.outerC} : Finset V) := hset ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem hc_mem
  by_cases ha1 : a' = T.outerA
  · by_cases hb1 : b' = T.outerB
    · have hc1 : c' = T.outerC := by
        rcases hc_mem with h | h | h
        · exact (hac (ha1.trans h.symm)).elim
        · exact (hbc (hb1.trans h.symm)).elim
        · exact h
      exact ⟨T, rfl, rfl, rfl, ha1.symm, hb1.symm, hc1.symm⟩
    · have hb2 : b' = T.outerC := by
        rcases hb_mem with h | h | h
        · exact (hab (ha1.trans h.symm)).elim
        · exact (hb1 h).elim
        · exact h
      have hc2 : c' = T.outerB := by
        rcases hc_mem with h | h | h
        · exact (hac (ha1.trans h.symm)).elim
        · exact h
        · exact (hbc (hb2.trans h.symm)).elim
      exact ⟨T.mirror, rfl, rfl, T.mirror_innerFaces, ha1.symm, hb2.symm, hc2.symm⟩
  · by_cases ha2 : a' = T.outerB
    · by_cases hb1 : b' = T.outerC
      · have hc1 : c' = T.outerA := by
          rcases hc_mem with h | h | h
          · exact h
          · exact (hac (ha2.trans h.symm)).elim
          · exact (hbc (hb1.trans h.symm)).elim
        exact ⟨T.shiftOuter, rfl, rfl, T.shiftOuter_innerFaces, ha2.symm, hb1.symm, hc1.symm⟩
      · have hb2 : b' = T.outerA := by
          rcases hb_mem with h | h | h
          · exact h
          · exact (hab (ha2.trans h.symm)).elim
          · exact (hb1 h).elim
        have hc2 : c' = T.outerC := by
          rcases hc_mem with h | h | h
          · exact (hbc (hb2.trans h.symm)).elim
          · exact (hac (ha2.trans h.symm)).elim
          · exact h
        exact ⟨T.shiftOuter.mirror, rfl, rfl,
          T.shiftOuter.mirror_innerFaces.trans T.shiftOuter_innerFaces,
          ha2.symm, hb2.symm, hc2.symm⟩
    · have ha3 : a' = T.outerC := by
        rcases ha_mem with h | h | h
        · exact (ha1 h).elim
        · exact (ha2 h).elim
        · exact h
      by_cases hb1 : b' = T.outerA
      · have hc1 : c' = T.outerB := by
          rcases hc_mem with h | h | h
          · exact (hbc (hb1.trans h.symm)).elim
          · exact h
          · exact (hac (ha3.trans h.symm)).elim
        exact ⟨T.shiftOuter.shiftOuter, rfl, rfl,
          T.shiftOuter.shiftOuter_innerFaces.trans T.shiftOuter_innerFaces,
          ha3.symm, hb1.symm, hc1.symm⟩
      · have hb2 : b' = T.outerB := by
          rcases hb_mem with h | h | h
          · exact (hb1 h).elim
          · exact h
          · exact (hab (ha3.trans h.symm)).elim
        have hc2 : c' = T.outerA := by
          rcases hc_mem with h | h | h
          · exact h
          · exact (hbc (hb2.trans h.symm)).elim
          · exact (hac (ha3.trans h.symm)).elim
        exact ⟨T.shiftOuter.shiftOuter.mirror, rfl, rfl,
          T.shiftOuter.shiftOuter.mirror_innerFaces.trans
            (T.shiftOuter.shiftOuter_innerFaces.trans T.shiftOuter_innerFaces),
          ha3.symm, hb2.symm, hc2.symm⟩

/-! ### Separating 3-Cycle Splitting (`splitSeparatingTriangle`) -/

/-- Packaged result of splitting `T` along a separating 3-cycle `(x, y, z)`. -/
structure Sep3SplitResult (T : PlanarTriangulation V) (x y z : V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) where
  T_ext : PlanarTriangulation V
  T_int : PlanarTriangulation V
  -- Outer faces
  hext_outerA : T_ext.outerA = T.outerA
  hext_outerB : T_ext.outerB = T.outerB
  hext_outerC : T_ext.outerC = T.outerC
  hint_outer_set : ({T_int.outerA, T_int.outerB, T_int.outerC} : Finset V) = {x, y, z}
  -- Graph & vertex decomposition
  hext_le : T_ext.G ≤ T.G
  hint_le : T_int.G ≤ T.G
  hsup : T_ext.G ⊔ T_int.G = T.G
  hinf_adj : ∀ u v : V, (T_ext.G ⊓ T_int.G).Adj u v ↔
    u ≠ v ∧ u ∈ ({x, y, z} : Finset V) ∧ v ∈ ({x, y, z} : Finset V)
  hverts_union : T_ext.verts ∪ T_int.verts = T.verts
  hverts_inter : T_ext.verts ∩ T_int.verts = {x, y, z}
  -- Inner face decomposition
  hsep_mem_ext : mkTri hxy hxz hyz ∈ T_ext.innerFaces
  hsep_not_mem_T : mkTri hxy hxz hyz ∉ T.innerFaces
  hsep_not_mem_int : mkTri hxy hxz hyz ∉ T_int.innerFaces
  hfaces_disj : Disjoint (T_ext.innerFaces.erase (mkTri hxy hxz hyz)) T_int.innerFaces
  hfaces_union : (T_ext.innerFaces.erase (mkTri hxy hxz hyz)) ∪ T_int.innerFaces = T.innerFaces
  -- Strict edge decrease for strong induction!
  hext_lt : T_ext.numEdges < T.numEdges
  hint_lt : T_int.numEdges < T.numEdges

/-- Helper: in any `PlanarTriangulation`, if an inner face `t` equals `T.outerTri`, then `T.numEdges = 3`. -/
lemma outerTri_not_mem_innerFaces_of_gt_three (hgt : 3 < T.numEdges) :
    T.outerTri ∉ T.innerFaces := by
  intro hmem
  rcases (T.mem_innerFaces_iff T.outerTri).mp hmem with ⟨d, hnd, htri_eq⟩
  let d_ab : GraphDart T.G := ⟨(T.outerA, T.outerB), T.houter_ab⟩
  let d_bc : GraphDart T.G := ⟨(T.outerB, T.outerC), T.houter_bc⟩
  let d_ca : GraphDart T.G := ⟨(T.outerC, T.outerA), T.houter_ca⟩
  let d_ac : GraphDart T.G := T.outerFaceDart
  let d_cb : GraphDart T.G := ⟨(T.outerC, T.outerB), (T.G.adj_comm _ _).mp T.houter_bc⟩
  let d_ba : GraphDart T.G := ⟨(T.outerB, T.outerA), (T.G.adj_comm _ _).mp T.houter_ab⟩
  have hccw_orb : orbitSet T.emb.φ d = {d_ab, d_bc, d_ca} := by
    have hsub : orbitSet T.emb.φ d ⊆ {d_ab, d_bc, d_ca} := by
      intro x hx
      have hx_not_out : x ∉ T.outerFaceOrbit := fun h => hnd ((mem_orbitSet.mp h).trans (mem_orbitSet.mp hx).symm)
      rw [T.outerFaceOrbit_mem_iff] at hx_not_out
      have htri_x : (T.emb.triOfFaceDart x (T.htri x)).1 = {T.outerA, T.outerB, T.outerC} := by
        rw [T.emb.triOfFaceDart_sameCycle (T.htri x) (T.htri d) (mem_orbitSet.mp hx).symm, htri_eq]; rfl
      rw [T.emb.triOfFaceDart_eq_mkTri] at htri_x
      have hx1 : x.1.1 ∈ ({T.outerA, T.outerB, T.outerC} : Finset V) := htri_x ▸ by simp
      have hx2 : x.1.2 ∈ ({T.outerA, T.outerB, T.outerC} : Finset V) := htri_x ▸ by simp
      have hne := T.G.ne_of_adj x.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with h1 | h1 | h1 <;> rcases hx2 with h2 | h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · have heq : x = d_ab := Subtype.ext (Prod.ext h1 h2); rw [heq]; simp
      · have heq : x = d_ac := Subtype.ext (Prod.ext h1 h2); exact (hx_not_out (Or.inl heq)).elim
      · have heq : x = d_ba := Subtype.ext (Prod.ext h1 h2); exact (hx_not_out (Or.inr (Or.inr heq))).elim
      · exact (hne (h1.trans h2.symm)).elim
      · have heq : x = d_bc := Subtype.ext (Prod.ext h1 h2); rw [heq]; simp
      · have heq : x = d_ca := Subtype.ext (Prod.ext h1 h2); rw [heq]; simp
      · have heq : x = d_cb := Subtype.ext (Prod.ext h1 h2); exact (hx_not_out (Or.inr (Or.inl heq))).elim
      · exact (hne (h1.trans h2.symm)).elim
    apply Finset.eq_of_subset_of_card_le hsub
    rw [T.htri d]
    calc ({d_ab, d_bc, d_ca} : Finset (GraphDart T.G)).card
      _ ≤ ({d_bc, d_ca} : Finset (GraphDart T.G)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      _ = 3 := rfl
  let S : Finset (GraphDart T.G) := T.outerFaceOrbit ∪ orbitSet T.emb.φ d
  have hS_α : ∀ x ∈ S, dartAlpha T.G x ∈ S := by
    intro x hx
    have hout_sub : ({d_ac, d_cb, d_ba} : Finset (GraphDart T.G)) ⊆ S := by
      have heq : ({d_ac, d_cb, d_ba} : Finset (GraphDart T.G)) = T.outerFaceOrbit := T.outerFaceOrbit_eq.symm
      rw [heq]; exact Finset.subset_union_left
    have hin_sub : ({d_ab, d_bc, d_ca} : Finset (GraphDart T.G)) ⊆ S := by
      rw [← hccw_orb]; exact Finset.subset_union_right
    rcases Finset.mem_union.mp hx with h | h
    · rcases (T.outerFaceOrbit_mem_iff x).mp h with rfl | rfl | rfl
      · exact hin_sub (by have : dartAlpha T.G T.outerFaceDart = d_ca := Subtype.ext rfl; rw [this]; simp)
      · exact hin_sub (by have : dartAlpha T.G T.outerFaceDartCB = d_bc := Subtype.ext rfl; rw [this]; simp)
      · exact hin_sub (by have : dartAlpha T.G T.outerFaceDartBA = d_ab := Subtype.ext rfl; rw [this]; simp)
    · rw [hccw_orb] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hout_sub (by have : dartAlpha T.G d_ab = d_ba := Subtype.ext rfl; rw [this]; simp)
      · exact hout_sub (by have : dartAlpha T.G d_bc = d_cb := Subtype.ext rfl; rw [this]; simp)
      · exact hout_sub (by have : dartAlpha T.G d_ca = d_ac := Subtype.ext rfl; rw [this]; simp)
  have hS_σ : ∀ x ∈ S, T.emb.σ x ∈ S := by
    intro x hx
    have hσ_eq : T.emb.σ x = dartAlpha T.G (T.emb.φ⁻¹ x) := by
      apply (dartAlpha T.G).injective
      rw [dartAlpha_inv]
      apply T.emb.φ.injective
      have h1 : T.emb.φ (T.emb.φ⁻¹ x) = x := Equiv.apply_symm_apply T.emb.φ x
      rw [h1]
      change T.emb.σ⁻¹ (dartAlpha T.G (dartAlpha T.G (T.emb.σ x))) = x
      rw [dartAlpha_inv]
      exact Equiv.symm_apply_apply T.emb.σ x
    rw [hσ_eq]
    apply hS_α
    simp only [S, Finset.mem_union, outerFaceOrbit, mem_orbitSet] at hx ⊢
    rcases hx with hx | hx
    · left; exact hx.trans ⟨-1, rfl⟩
    · right; exact hx.trans ⟨-1, rfl⟩
  have hall_in_S : ∀ x : GraphDart T.G, x ∈ S := by
    intro x
    have hreach : T.emb.toDartMap.MapReach T.outerFaceDart x := by
      rw [T.emb.toDartMap_mapReach_iff]
      apply T.hconn_active
      · classical simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨_, T.outerFaceDart.2⟩
      · classical simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨_, x.2⟩
    have h0 : T.outerFaceDart ∈ S := Finset.mem_union_left _ (mem_orbitSet_self _ _)
    induction hreach with
    | refl => exact h0
    | @tail b c _ hbc ih =>
      rcases hbc with rfl | rfl
      · exact hS_α b ih
      · exact hS_σ b ih
  have hcardD : Fintype.card (GraphDart T.G) ≤ 6 := by
    calc Fintype.card (GraphDart T.G) = (Finset.univ : Finset (GraphDart T.G)).card := rfl
      _ ≤ S.card := Finset.card_le_card (fun x _ => hall_in_S x)
      _ ≤ T.outerFaceOrbit.card + (orbitSet T.emb.φ d).card := Finset.card_union_le _ _
      _ = 6 := by rw [outerFaceOrbit, T.htri T.outerFaceDart, T.htri d]
  classical
  have h2E := two_mul_numOrbits_involution T.emb.toDartMap.α_inv T.emb.toDartMap.α_no_fix
  change 2 * T.emb.toDartMap.numEdges = Fintype.card (GraphDart T.G) at h2E
  rw [T.emb.toDartMap_numEdges] at h2E
  have hgt' : 3 < T.G.edgeFinset.card := by
    unfold numEdges at hgt; convert hgt using 1
  omega

/-! #### Modular Helpers for `splitSeparatingTriangle` -/

section SplitSep3Helpers

variable {x y z : V}

omit [Fintype V] [DecidableEq V] in
private lemma cyc3_len : 3 ≤ ([x, y, z] : List V).length := le_rfl

omit [Fintype V] [DecidableEq V] in
private lemma cyc3_next_0 : cycNext (cyc3_len (x := x) (y := y) (z := z)) ⟨0, by simp⟩ = ⟨1, by simp⟩ := by
  apply Fin.ext; simp [cycNext]

omit [Fintype V] [DecidableEq V] in
private lemma cyc3_next_1 : cycNext (cyc3_len (x := x) (y := y) (z := z)) ⟨1, by simp⟩ = ⟨2, by simp⟩ := by
  apply Fin.ext; simp [cycNext]

omit [Fintype V] [DecidableEq V] in
private lemma cyc3_next_2 : cycNext (cyc3_len (x := x) (y := y) (z := z)) ⟨2, by simp⟩ = ⟨0, by simp⟩ := by
  apply Fin.ext; simp [cycNext]

omit [Fintype V] [DecidableEq V] in
private lemma cyc3_prev_0 : cycPrev (cyc3_len (x := x) (y := y) (z := z)) ⟨0, by simp⟩ = ⟨2, by simp⟩ := by
  apply Fin.ext; simp [cycPrev]

omit [Fintype V] [DecidableEq V] in
private lemma cyc3_prev_1 : cycPrev (cyc3_len (x := x) (y := y) (z := z)) ⟨1, by simp⟩ = ⟨0, by simp⟩ := by
  apply Fin.ext; simp [cycPrev]

omit [Fintype V] [DecidableEq V] in
private lemma cyc3_prev_2 : cycPrev (cyc3_len (x := x) (y := y) (z := z)) ⟨2, by simp⟩ = ⟨1, by simp⟩ := by
  apply Fin.ext; simp [cycPrev]

private lemma cyc3_adj (hxy : T.G.Adj x y) (hyz : T.G.Adj y z) (hzx : T.G.Adj z x) :
    ∀ i : Fin ([x, y, z] : List V).length,
      T.G.Adj (([x, y, z] : List V).get i) (([x, y, z] : List V).get (cycNext cyc3_len i)) := by
  intro ⟨i, hi⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
  rcases hi' with rfl | rfl | rfl
  · rw [cyc3_next_0]; exact hxy
  · rw [cyc3_next_1]; exact hyz
  · rw [cyc3_next_2]; exact hzx

omit [Fintype V] in
private lemma cyc3_graph_adj_iff (hne_xy : x ≠ y) (hne_yz : y ≠ z) (hne_zx : z ≠ x)
    (hnodup : ([x, y, z] : List V).Nodup) (u v : V) :
    (cycleGraph [x, y, z] cyc3_len).Adj u v ↔
      u ≠ v ∧ u ∈ ({x, y, z} : Finset V) ∧ v ∈ ({x, y, z} : Finset V) := by
  rw [cycleGraph_adj_iff [x, y, z] cyc3_len hnodup]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi' with rfl | rfl | rfl
    · rw [cyc3_next_0] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne_xy, hne_xy.symm]
    · rw [cyc3_next_1] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne_yz, hne_yz.symm]
    · rw [cyc3_next_2] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne_zx, hne_zx.symm]
  · rintro ⟨huv, hu, hv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact ⟨⟨0, by simp⟩, Or.inl ⟨rfl, by rw [cyc3_next_0]; rfl⟩⟩
    · exact ⟨⟨2, by simp⟩, Or.inr ⟨by rw [cyc3_next_2]; rfl, rfl⟩⟩
    · exact ⟨⟨0, by simp⟩, Or.inr ⟨by rw [cyc3_next_0]; rfl, rfl⟩⟩
    · exact (huv rfl).elim
    · exact ⟨⟨1, by simp⟩, Or.inl ⟨rfl, by rw [cyc3_next_1]; rfl⟩⟩
    · exact ⟨⟨2, by simp⟩, Or.inl ⟨rfl, by rw [cyc3_next_2]; rfl⟩⟩
    · exact ⟨⟨1, by simp⟩, Or.inr ⟨by rw [cyc3_next_1]; rfl, rfl⟩⟩
    · exact (huv rfl).elim

private lemma orbit_card_three_of_cycle {α : Type*} [Fintype α] [DecidableEq α]
    (f : Perm α) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : f a = b) (h2 : f b = c) (h3 : f c = a) :
    (orbitSet f a).card = 3 := by
  have horb : orbitSet f a = {a, b, c} := by
    ext w; simp only [mem_orbitSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      obtain ⟨k, rfl⟩ := hw.exists_nat_pow_eq; clear hw
      have hpow : ∀ n : ℕ, (f ^ n) a = if n % 3 = 0 then a else if n % 3 = 1 then b else c := by
        intro n; induction n with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', Perm.mul_apply, ihm]
          by_cases h0 : m % 3 = 0
          · have : (m + 1) % 3 = 1 := by omega
            simp [h0, this, h1]
          · by_cases h01 : m % 3 = 1
            · have : (m + 1) % 3 = 2 := by omega
              simp [h01, this, h2]
            · have : (m + 1) % 3 = 0 := by omega
              simp [h0, h01, this, h3]
      rw [hpow]; split_ifs <;> simp
    · rintro (rfl | rfl | rfl)
      · exact Perm.SameCycle.rfl
      · exact ⟨1, h1⟩
      · exact Perm.SameCycle.trans ⟨1, h1⟩ ⟨1, h2⟩
  rw [horb, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma splitSep3_int_φ_eq
    {hnodup : ([x, y, z] : List V).Nodup}
    {hadj : ∀ i : Fin ([x, y, z] : List V).length,
      T.G.Adj (([x, y, z] : List V).get i) (([x, y, z] : List V).get (cycNext cyc3_len i))}
    (res : UnzipCycleResult T.emb [x, y, z] cyc3_len hnodup hadj)
    (i : Fin ([x, y, z] : List V).length) (d : GraphDart res.G_int)
    (hd : d.1 = (([x, y, z] : List V).get (cycNext cyc3_len i), ([x, y, z] : List V).get i)) :
    (res.M_int.φ d).1 = (([x, y, z] : List V).get i, ([x, y, z] : List V).get (cycPrev cyc3_len i)) := by
  have h := res.hint_φ_cyc i
  have heq : d = ⟨(([x, y, z] : List V).get (cycNext cyc3_len i), ([x, y, z] : List V).get i),
      res.hcyc_int ((cycleGraph_adj_iff [x, y, z] cyc3_len hnodup _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩)⟩ :=
    Subtype.ext hd
  rw [heq]; exact h

private lemma splitSep3_ext_φ_eq
    {hnodup : ([x, y, z] : List V).Nodup}
    {hadj : ∀ i : Fin ([x, y, z] : List V).length,
      T.G.Adj (([x, y, z] : List V).get i) (([x, y, z] : List V).get (cycNext cyc3_len i))}
    (res : UnzipCycleResult T.emb [x, y, z] cyc3_len hnodup hadj)
    (i : Fin ([x, y, z] : List V).length) (d : GraphDart res.G_ext)
    (hd : d.1 = (([x, y, z] : List V).get i, ([x, y, z] : List V).get (cycNext cyc3_len i))) :
    (res.M_ext.φ d).1 =
      (([x, y, z] : List V).get (cycNext cyc3_len i), ([x, y, z] : List V).get (cycNext cyc3_len (cycNext cyc3_len i))) := by
  have h := res.hext_φ_cyc i
  have heq : d = ⟨(([x, y, z] : List V).get i, ([x, y, z] : List V).get (cycNext cyc3_len i)),
      res.hcyc_ext ((cycleGraph_adj_iff [x, y, z] cyc3_len hnodup _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)⟩ :=
    Subtype.ext hd
  rw [heq]; exact h

private lemma splitSep3_int_tri
    (hne_xy : x ≠ y) (hne_yz : y ≠ z) (hne_zx : z ≠ x)
    (hnodup : ([x, y, z] : List V).Nodup)
    (hadj : ∀ i : Fin ([x, y, z] : List V).length,
      T.G.Adj (([x, y, z] : List V).get i) (([x, y, z] : List V).get (cycNext cyc3_len i)))
    (res : UnzipCycleResult T.emb [x, y, z] cyc3_len hnodup hadj) :
    ∀ d : GraphDart res.G_int, (orbitSet res.M_int.φ d).card = 3 := by
  have hcyc_adj := cyc3_graph_adj_iff hne_xy hne_yz hne_zx hnodup
  let d0 : GraphDart res.G_int := ⟨(y, x), res.hcyc_int ((hcyc_adj y x).mpr ⟨hne_xy.symm, by simp, by simp⟩)⟩
  let d1 : GraphDart res.G_int := ⟨(x, z), res.hcyc_int ((hcyc_adj x z).mpr ⟨hne_zx.symm, by simp, by simp⟩)⟩
  let d2 : GraphDart res.G_int := ⟨(z, y), res.hcyc_int ((hcyc_adj z y).mpr ⟨hne_yz.symm, by simp, by simp⟩)⟩
  have hφ0 : res.M_int.φ d0 = d1 := Subtype.ext <| by
    have h := splitSep3_int_φ_eq T res ⟨0, by simp⟩ d0 (by rw [cyc3_next_0]; rfl)
    rw [cyc3_prev_0] at h; exact h
  have hφ1 : res.M_int.φ d1 = d2 := Subtype.ext <| by
    have h := splitSep3_int_φ_eq T res ⟨2, by simp⟩ d1 (by rw [cyc3_next_2]; rfl)
    rw [cyc3_prev_2] at h; exact h
  have hφ2 : res.M_int.φ d2 = d0 := Subtype.ext <| by
    have h := splitSep3_int_φ_eq T res ⟨1, by simp⟩ d2 (by rw [cyc3_next_1]; rfl)
    rw [cyc3_prev_1] at h; exact h
  intro d
  by_cases hcyc : ∃ i : Fin ([x, y, z] : List V).length,
      d.1 = (([x, y, z] : List V).get (cycNext cyc3_len i), ([x, y, z] : List V).get i)
  · rcases hcyc with ⟨⟨i, hi⟩, hdi⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    have hsc : res.M_int.φ.SameCycle d0 d := by
      rcases hi' with rfl | rfl | rfl
      · rw [cyc3_next_0] at hdi
        have : d = d0 := Subtype.ext hdi; rw [this]
      · rw [cyc3_next_1] at hdi
        have : d = d2 := Subtype.ext hdi; rw [this]
        exact Perm.SameCycle.trans ⟨1, hφ0⟩ ⟨1, hφ1⟩
      · rw [cyc3_next_2] at hdi
        have : d = d1 := Subtype.ext hdi; rw [this]
        exact ⟨1, hφ0⟩
    rw [orbitSet_eq_iff.mpr hsc.symm]
    exact orbit_card_three_of_cycle res.M_int.φ
      (fun h => hne_xy.symm (congrArg (fun u : GraphDart res.G_int => u.1.1) h))
      (fun h => hne_yz (congrArg (fun u : GraphDart res.G_int => u.1.1) h))
      (fun h => hne_zx.symm (congrArg (fun u : GraphDart res.G_int => u.1.1) h))
      hφ0 hφ1 hφ2
  · push Not at hcyc
    let dT : GraphDart T.G := ⟨d.1, res.hint_le d.2⟩
    have his : res.isIntDart dT := (res.hint_φ_old d hcyc).2
    obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hint_orbit_eq dT his
    have hd_eq : d' = d := Subtype.ext hd'_val
    rw [hd_eq] at horb_eq
    have h1 := Finset.card_image_of_injective (orbitSet res.M_int.φ d) Subtype.val_injective
    have h2 := Finset.card_image_of_injective (orbitSet T.emb.φ dT) Subtype.val_injective
    rw [← h1, horb_eq, h2]
    exact T.htri dT

private lemma splitSep3_ext_tri
    (hne_xy : x ≠ y) (hne_yz : y ≠ z) (hne_zx : z ≠ x)
    (hnodup : ([x, y, z] : List V).Nodup)
    (hadj : ∀ i : Fin ([x, y, z] : List V).length,
      T.G.Adj (([x, y, z] : List V).get i) (([x, y, z] : List V).get (cycNext cyc3_len i)))
    (res : UnzipCycleResult T.emb [x, y, z] cyc3_len hnodup hadj) :
    ∀ d : GraphDart res.G_ext, (orbitSet res.M_ext.φ d).card = 3 := by
  have hcyc_adj := cyc3_graph_adj_iff hne_xy hne_yz hne_zx hnodup
  let d0 : GraphDart res.G_ext := ⟨(x, y), res.hcyc_ext ((hcyc_adj x y).mpr ⟨hne_xy, by simp, by simp⟩)⟩
  let d1 : GraphDart res.G_ext := ⟨(y, z), res.hcyc_ext ((hcyc_adj y z).mpr ⟨hne_yz, by simp, by simp⟩)⟩
  let d2 : GraphDart res.G_ext := ⟨(z, x), res.hcyc_ext ((hcyc_adj z x).mpr ⟨hne_zx, by simp, by simp⟩)⟩
  have hφ0 : res.M_ext.φ d0 = d1 := Subtype.ext <| by
    have h := splitSep3_ext_φ_eq T res ⟨0, by simp⟩ d0 (by rw [cyc3_next_0]; rfl)
    rw [cyc3_next_0, cyc3_next_1] at h; exact h
  have hφ1 : res.M_ext.φ d1 = d2 := Subtype.ext <| by
    have h := splitSep3_ext_φ_eq T res ⟨1, by simp⟩ d1 (by rw [cyc3_next_1]; rfl)
    rw [cyc3_next_1, cyc3_next_2] at h; exact h
  have hφ2 : res.M_ext.φ d2 = d0 := Subtype.ext <| by
    have h := splitSep3_ext_φ_eq T res ⟨2, by simp⟩ d2 (by rw [cyc3_next_2]; rfl)
    rw [cyc3_next_2, cyc3_next_0] at h; exact h
  intro d
  by_cases hcyc : ∃ i : Fin ([x, y, z] : List V).length,
      d.1 = (([x, y, z] : List V).get i, ([x, y, z] : List V).get (cycNext cyc3_len i))
  · rcases hcyc with ⟨⟨i, hi⟩, hdi⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    have hsc : res.M_ext.φ.SameCycle d0 d := by
      rcases hi' with rfl | rfl | rfl
      · rw [cyc3_next_0] at hdi
        have : d = d0 := Subtype.ext hdi; rw [this]
      · rw [cyc3_next_1] at hdi
        have : d = d1 := Subtype.ext hdi; rw [this]
        exact ⟨1, hφ0⟩
      · rw [cyc3_next_2] at hdi
        have : d = d2 := Subtype.ext hdi; rw [this]
        exact Perm.SameCycle.trans ⟨1, hφ0⟩ ⟨1, hφ1⟩
    rw [orbitSet_eq_iff.mpr hsc.symm]
    exact orbit_card_three_of_cycle res.M_ext.φ
      (fun h => hne_xy (congrArg (fun u : GraphDart res.G_ext => u.1.1) h))
      (fun h => hne_zx.symm (congrArg (fun u : GraphDart res.G_ext => u.1.1) h))
      (fun h => hne_yz (congrArg (fun u : GraphDart res.G_ext => u.1.1) h))
      hφ0 hφ1 hφ2
  · push Not at hcyc
    let dT : GraphDart T.G := ⟨d.1, res.hext_le d.2⟩
    have hnot : ¬ res.isIntDart dT := (res.hext_φ_old d hcyc).2
    obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hext_orbit_eq dT hnot
    have hd_eq : d' = d := Subtype.ext hd'_val
    rw [hd_eq] at horb_eq
    have h1 := Finset.card_image_of_injective (orbitSet res.M_ext.φ d) Subtype.val_injective
    have h2 := Finset.card_image_of_injective (orbitSet T.emb.φ dT) Subtype.val_injective
    rw [← h1, horb_eq, h2]
    exact T.htri dT

private lemma splitSep3_int_gt3
    (hxy : T.G.Adj x y) (hne_xy : x ≠ y) (hne_yz : y ≠ z) (hne_zx : z ≠ x)
    (hnot_face : ∀ d : GraphDart T.G, (T.emb.triOfFaceDart d (T.htri d)).1 ≠ {x, y, z})
    (hnodup : ([x, y, z] : List V).Nodup)
    (hadj : ∀ i : Fin ([x, y, z] : List V).length,
      T.G.Adj (([x, y, z] : List V).get i) (([x, y, z] : List V).get (cycNext cyc3_len i)))
    (res : UnzipCycleResult T.emb [x, y, z] cyc3_len hnodup hadj) :
    3 < (by classical exact res.G_int.edgeFinset.card) := by
  classical
  have hcyc_adj := cyc3_graph_adj_iff hne_xy hne_yz hne_zx hnodup
  by_contra hle3
  have hG_eq : res.G_int = cycleGraph [x, y, z] cyc3_len := by
    have hsub : (cycleGraph [x, y, z] cyc3_len).edgeFinset ⊆ res.G_int.edgeFinset := fun e he => by
      induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (res.hcyc_int (SimpleGraph.mem_edgeFinset.mp he))
    have hcard_c : (cycleGraph [x, y, z] cyc3_len).edgeFinset.card = 3 := by
      rw [cycleGraph_card_edges [x, y, z] cyc3_len hnodup]; rfl
    have hfin_eq : (cycleGraph [x, y, z] cyc3_len).edgeFinset = res.G_int.edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    ext a b
    have := Finset.ext_iff.mp hfin_eq s(a, b)
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using this.symm
  let dxy : GraphDart T.G := ⟨(x, y), hxy⟩
  have his : res.isIntDart dxy := by
    have heq : dxy = ⟨(([x, y, z] : List V).get ⟨0, by simp⟩,
        ([x, y, z] : List V).get (cycNext cyc3_len ⟨0, by simp⟩)), hadj ⟨0, by simp⟩⟩ :=
      Subtype.ext (by dsimp only [dxy]; rw [cyc3_next_0]; rfl)
    rw [heq]; exact res.hisInt_cyc_fwd ⟨0, by simp⟩
  obtain ⟨d', _, _, horb_eq⟩ := res.hint_orbit_eq dxy his
  have hverts_sub : (orbitSet res.M_int.φ d').image (fun u => u.1.1) ⊆ {x, y, z} := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
    have hu : (cycleGraph [x, y, z] cyc3_len).Adj u.1.1 u.1.2 := hG_eq ▸ u.2
    exact ((hcyc_adj u.1.1 u.1.2).mp hu).2.1
  have hverts_T : (T.emb.triOfFaceDart dxy (T.htri dxy)).1 = {x, y, z} := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [(T.emb.triOfFaceDart dxy (T.htri dxy)).2,
      Finset.card_insert_of_notMem (by simp [hne_xy, hne_zx.symm]), Finset.card_pair hne_yz])
    intro v hv
    change v ∈ (orbitSet T.emb.φ dxy).image (fun u => u.1.1) at hv
    have hfst_eq : (orbitSet res.M_int.φ d').image (fun u => u.1.1) =
        (orbitSet T.emb.φ dxy).image (fun u => u.1.1) := by
      have h1 : (orbitSet res.M_int.φ d').image (fun u => u.1.1) =
          ((orbitSet res.M_int.φ d').image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet T.emb.φ dxy).image (fun u => u.1.1) =
          ((orbitSet T.emb.φ dxy).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, horb_eq, ← h2]
    rw [← hfst_eq] at hv
    exact hverts_sub hv
  exact hnot_face dxy hverts_T

private lemma splitSep3_ext_gt3
    (hxy : T.G.Adj x y) (hne_xy : x ≠ y) (hne_yz : y ≠ z) (hne_zx : z ≠ x)
    (hnot_face : ∀ d : GraphDart T.G, (T.emb.triOfFaceDart d (T.htri d)).1 ≠ {x, y, z})
    (hnodup : ([x, y, z] : List V).Nodup)
    (hadj : ∀ i : Fin ([x, y, z] : List V).length,
      T.G.Adj (([x, y, z] : List V).get i) (([x, y, z] : List V).get (cycNext cyc3_len i)))
    (res : UnzipCycleResult T.emb [x, y, z] cyc3_len hnodup hadj) :
    3 < (by classical exact res.G_ext.edgeFinset.card) := by
  classical
  have hcyc_adj := cyc3_graph_adj_iff hne_xy hne_yz hne_zx hnodup
  by_contra hle3
  have hG_eq : res.G_ext = cycleGraph [x, y, z] cyc3_len := by
    have hsub : (cycleGraph [x, y, z] cyc3_len).edgeFinset ⊆ res.G_ext.edgeFinset := fun e he => by
      induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (res.hcyc_ext (SimpleGraph.mem_edgeFinset.mp he))
    have hcard_c : (cycleGraph [x, y, z] cyc3_len).edgeFinset.card = 3 := by
      rw [cycleGraph_card_edges [x, y, z] cyc3_len hnodup]; rfl
    have hfin_eq : (cycleGraph [x, y, z] cyc3_len).edgeFinset = res.G_ext.edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    ext a b
    have := Finset.ext_iff.mp hfin_eq s(a, b)
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using this.symm
  let dyx : GraphDart T.G := ⟨(y, x), (T.G.adj_comm _ _).mp hxy⟩
  have hnot : ¬ res.isIntDart dyx := by
    have heq : dyx = ⟨(([x, y, z] : List V).get (cycNext cyc3_len ⟨0, by simp⟩),
        ([x, y, z] : List V).get ⟨0, by simp⟩), (T.G.adj_comm _ _).mp (hadj ⟨0, by simp⟩)⟩ :=
      Subtype.ext (by dsimp only [dyx]; rw [cyc3_next_0]; rfl)
    rw [heq]; exact res.hisInt_cyc_bwd ⟨0, by simp⟩
  obtain ⟨d', _, _, horb_eq⟩ := res.hext_orbit_eq dyx hnot
  have hverts_sub : (orbitSet res.M_ext.φ d').image (fun u => u.1.1) ⊆ {x, y, z} := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
    have hu : (cycleGraph [x, y, z] cyc3_len).Adj u.1.1 u.1.2 := hG_eq ▸ u.2
    exact ((hcyc_adj u.1.1 u.1.2).mp hu).2.1
  have hverts_T : (T.emb.triOfFaceDart dyx (T.htri dyx)).1 = {x, y, z} := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [(T.emb.triOfFaceDart dyx (T.htri dyx)).2,
      Finset.card_insert_of_notMem (by simp [hne_xy, hne_zx.symm]), Finset.card_pair hne_yz])
    intro v hv
    change v ∈ (orbitSet T.emb.φ dyx).image (fun u => u.1.1) at hv
    have hfst_eq : (orbitSet res.M_ext.φ d').image (fun u => u.1.1) =
        (orbitSet T.emb.φ dyx).image (fun u => u.1.1) := by
      have h1 : (orbitSet res.M_ext.φ d').image (fun u => u.1.1) =
          ((orbitSet res.M_ext.φ d').image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet T.emb.φ dyx).image (fun u => u.1.1) =
          ((orbitSet T.emb.φ dyx).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, horb_eq, ← h2]
    rw [← hfst_eq] at hv
    exact hverts_sub hv
  exact hnot_face dyx hverts_T

omit [DecidableEq V] in
private lemma supportedOn_activeVerts (G : SimpleGraph V) :
    SupportedOn G (GenusZeroMap.activeVerts G) := fun u v huv => by
  classical
  simp [GenusZeroMap.activeVerts]
  exact ⟨⟨v, huv⟩, ⟨u, (G.adj_comm _ _).mp huv⟩⟩

private def splitSep3_caseInt
    (hxy : T.G.Adj x y) (hne_xy : x ≠ y) (hne_yz : y ≠ z) (hne_zx : z ≠ x)
    (hnot_face : ∀ d : GraphDart T.G, (T.emb.triOfFaceDart d (T.htri d)).1 ≠ {x, y, z})
    (hnodup : ([x, y, z] : List V).Nodup)
    (hadj : ∀ i : Fin ([x, y, z] : List V).length,
      T.G.Adj (([x, y, z] : List V).get i) (([x, y, z] : List V).get (cycNext cyc3_len i)))
    (res : UnzipCycleResult T.emb [x, y, z] cyc3_len hnodup hadj)
    (hout_int : res.isIntDart T.outerFaceDart) :
    Sep3SplitResult T x y z hne_xy hne_zx.symm hne_yz := by
  have hC_finset : ([x, y, z] : List V).toFinset = {x, y, z} := by ext v; simp
  have hcyc_adj := cyc3_graph_adj_iff hne_xy hne_yz hne_zx hnodup
  have hint_tri := splitSep3_int_tri T hne_xy hne_yz hne_zx hnodup hadj res
  have hext_tri := splitSep3_ext_tri T hne_xy hne_yz hne_zx hnodup hadj res
  have hint_gt3 := splitSep3_int_gt3 T hxy hne_xy hne_yz hne_zx hnot_face hnodup hadj res
  have hext_gt3 := splitSep3_ext_gt3 T hxy hne_xy hne_yz hne_zx hnot_face hnodup hadj res
  have hint_lt : (by classical exact res.G_int.edgeFinset.card) < T.numEdges := by
    classical
    have hs := res.hedge_sum; simp only [List.length_cons, List.length_nil] at hs
    have hT : T.numEdges = T.G.edgeFinset.card := by simp [numEdges]
    rw [hT]; omega
  have hext_lt : (by classical exact res.G_ext.edgeFinset.card) < T.numEdges := by
    classical
    have hs := res.hedge_sum; simp only [List.length_cons, List.length_nil] at hs
    have hT : T.numEdges = T.G.edgeFinset.card := by simp [numEdges]
    rw [hT]; omega
  have hsep_not_T : mkTri hne_xy hne_zx.symm hne_yz ∉ T.innerFaces := by
    intro hmem; rcases (T.mem_innerFaces_iff _).mp hmem with ⟨d, _, heq⟩
    exact hnot_face d (congrArg Subtype.val heq)
  have hout_ac : res.G_int.Adj T.outerA T.outerC :=
    (res.hG_int_adj_iff _ _).mpr (Or.inl ⟨(T.G.adj_comm _ _).mp T.houter_ca, hout_int⟩)
  have hout_cb_int : res.isIntDart T.outerFaceDartCB := by
    have := (res.hisInt_φ T.outerFaceDart).mpr hout_int; rwa [T.outer_φ_ac] at this
  have hout_cb : res.G_int.Adj T.outerC T.outerB :=
    (res.hG_int_adj_iff _ _).mpr (Or.inl ⟨(T.G.adj_comm _ _).mp T.houter_bc, hout_cb_int⟩)
  have hout_ba_int : res.isIntDart T.outerFaceDartBA := by
    have := (res.hisInt_φ T.outerFaceDartCB).mpr hout_cb_int
    rwa [T.outer_φ_cb] at this
  have hout_ba : res.G_int.Adj T.outerB T.outerA :=
    (res.hG_int_adj_iff _ _).mpr (Or.inl ⟨(T.G.adj_comm _ _).mp T.houter_ab, hout_ba_int⟩)
  let T_ext : PlanarTriangulation V :=
    { verts := GenusZeroMap.activeVerts res.G_int
      G := res.G_int
      hsupp := supportedOn_activeVerts res.G_int
      emb := res.M_int
      hact := rfl
      hconn := res.hint_conn
      htri := hint_tri
      outerA := T.outerA
      outerB := T.outerB
      outerC := T.outerC
      houter_ab := (res.G_int.adj_comm _ _).mp hout_ba
      houter_bc := (res.G_int.adj_comm _ _).mp hout_cb
      houter_ca := (res.G_int.adj_comm _ _).mp hout_ac
      houter_φ := by
        apply Subtype.ext
        have hne_cyc : ∀ i : Fin ([x, y, z] : List V).length,
            (T.outerA, T.outerC) ≠ (([x, y, z] : List V).get (cycNext cyc3_len i), ([x, y, z] : List V).get i) := by
          intro i heq
          have hd_eq : T.outerFaceDart =
              ⟨(([x, y, z] : List V).get (cycNext cyc3_len i), ([x, y, z] : List V).get i),
                (T.G.adj_comm _ _).mp (hadj i)⟩ := Subtype.ext heq
          exact res.hisInt_cyc_bwd i (hd_eq ▸ hout_int)
        rw [(res.hint_φ_old ⟨(T.outerA, T.outerC), hout_ac⟩ hne_cyc).1]
        exact congrArg Subtype.val T.outer_φ_ac }
  let T_int : PlanarTriangulation V :=
    { verts := GenusZeroMap.activeVerts res.G_ext
      G := res.G_ext
      hsupp := supportedOn_activeVerts res.G_ext
      emb := res.M_ext
      hact := rfl
      hconn := res.hext_conn
      htri := hext_tri
      outerA := x
      outerB := z
      outerC := y
      houter_ab := res.hcyc_ext ((hcyc_adj x z).mpr ⟨hne_zx.symm, by simp, by simp⟩)
      houter_bc := res.hcyc_ext ((hcyc_adj z y).mpr ⟨hne_yz.symm, by simp, by simp⟩)
      houter_ca := res.hcyc_ext ((hcyc_adj y x).mpr ⟨hne_xy.symm, by simp, by simp⟩)
      houter_φ := Subtype.ext <| by
        have h := splitSep3_ext_φ_eq T res ⟨0, by simp⟩
          ⟨(x, y), res.hcyc_ext ((hcyc_adj x y).mpr ⟨hne_xy, by simp, by simp⟩)⟩ (by rw [cyc3_next_0]; rfl)
        rw [cyc3_next_0, cyc3_next_1] at h; exact h }
  have hsep_mem_ext : mkTri hne_xy hne_zx.symm hne_yz ∈ T_ext.innerFaces := by
    rw [T_ext.mem_innerFaces_iff]
    let d_yx : GraphDart res.G_int := ⟨(y, x), res.hcyc_int ((hcyc_adj y x).mpr ⟨hne_xy.symm, by simp, by simp⟩)⟩
    have hd_tri : (res.M_int.triOfFaceDart d_yx (hint_tri d_yx)).1 = {x, y, z} := by
      rw [res.M_int.triOfFaceDart_eq_mkTri]
      have hφ := splitSep3_int_φ_eq T res ⟨0, by simp⟩ d_yx (by rw [cyc3_next_0]; rfl)
      rw [cyc3_prev_0] at hφ
      change ({y, x, (res.M_int.φ d_yx).1.2} : Finset V) = {x, y, z}
      rw [hφ]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl) <;> simp
    have hnd : ¬ T_ext.emb.φ.SameCycle T_ext.outerFaceDart d_yx := by
      intro hsc
      have htri_eq := congrArg Subtype.val (T_ext.emb.triOfFaceDart_sameCycle (T_ext.htri _) (T_ext.htri _) hsc)
      rw [hd_tri, T_ext.outerTri_eq_triOfFaceDart] at htri_eq
      exact hnot_face T.outerFaceDart (by rw [T.outerTri_eq_triOfFaceDart]; exact htri_eq)
    exact ⟨d_yx, hnd, Subtype.ext hd_tri⟩
  have hsep_not_int : mkTri hne_xy hne_zx.symm hne_yz ∉ T_int.innerFaces := by
    have htri_eq : T_int.outerTri = mkTri hne_xy hne_zx.symm hne_yz := by
      apply Subtype.ext; ext v; simp only [PlanarTriangulation.outerTri, T_int, mkTri, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl) <;> simp
    rw [← htri_eq]
    exact T_int.outerTri_not_mem_innerFaces_of_gt_three hext_gt3
  have hface_int_iff : ∀ t : Tri V, t ∈ T_int.innerFaces ↔
      ∃ d : GraphDart T.G, ¬ res.isIntDart d ∧ T.emb.triOfFaceDart d (T.htri d) = t := by
    intro t; rw [T_int.mem_innerFaces_iff]; constructor
    · rintro ⟨d, hnd, rfl⟩
      have hnot_cyc : ∀ i : Fin ([x, y, z] : List V).length,
          d.1 ≠ (([x, y, z] : List V).get i, ([x, y, z] : List V).get (cycNext cyc3_len i)) := by
        intro ⟨i, hi⟩ hdi; apply hnd
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
        rcases hi' with rfl | rfl | rfl
        · rw [cyc3_next_0] at hdi; have : d = T_int.outerFaceDart := Subtype.ext hdi; rw [this]
        · rw [cyc3_next_1] at hdi
          have hφ0 : T_int.emb.φ T_int.outerFaceDart = d := Subtype.ext <| by
            have h := splitSep3_ext_φ_eq T res ⟨0, by simp⟩ T_int.outerFaceDart (by rw [cyc3_next_0]; rfl)
            rw [cyc3_next_0, cyc3_next_1] at h; exact h.trans hdi.symm
          exact ⟨1, hφ0⟩
        · rw [cyc3_next_2] at hdi
          have hφ0 : T_int.emb.φ (T_int.emb.φ T_int.outerFaceDart) = d := Subtype.ext <| by
            have h := splitSep3_ext_φ_eq T res ⟨1, by simp⟩ (T_int.emb.φ T_int.outerFaceDart) (by rw [T_int.outer_φ_ac, cyc3_next_1]; rfl)
            rw [cyc3_next_1, cyc3_next_2] at h; exact h.trans hdi.symm
          exact ⟨2, by change (T_int.emb.φ * T_int.emb.φ) _ = _; exact hφ0⟩
      have hnot_d := (res.hext_φ_old d hnot_cyc).2
      obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hext_orbit_eq ⟨d.1, res.hext_le d.2⟩ hnot_d
      have hdeq : d' = d := Subtype.ext hd'_val
      rw [hdeq] at horb_eq
      refine ⟨⟨d.1, res.hext_le d.2⟩, hnot_d, Subtype.ext ?_⟩
      change (orbitSet T.emb.φ _).image (fun u => u.1.1) = (orbitSet res.M_ext.φ d).image (fun u => u.1.1)
      have h1 : (orbitSet res.M_ext.φ d).image (fun u => u.1.1) = ((orbitSet res.M_ext.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet T.emb.φ ⟨d.1, res.hext_le d.2⟩).image (fun u => u.1.1) = ((orbitSet T.emb.φ ⟨d.1, res.hext_le d.2⟩).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, h2, horb_eq]
    · rintro ⟨d, hnot_d, rfl⟩
      obtain ⟨d', _, hd'_ne, horb_eq⟩ := res.hext_orbit_eq d hnot_d
      have hnd : ¬ T_int.emb.φ.SameCycle T_int.outerFaceDart d' := by
        intro hsc
        rcases (T_int.outerFaceOrbit_mem_iff d').mp (mem_orbitSet.mpr hsc) with rfl | rfl | rfl
        · exact hd'_ne ⟨0, by simp⟩ (by rw [cyc3_next_0]; rfl)
        · exact hd'_ne ⟨1, by simp⟩ (by rw [cyc3_next_1]; rfl)
        · exact hd'_ne ⟨2, by simp⟩ (by rw [cyc3_next_2]; rfl)
      refine ⟨d', hnd, Subtype.ext ?_⟩
      change (orbitSet res.M_ext.φ d').image (fun u => u.1.1) = (orbitSet T.emb.φ d).image (fun u => u.1.1)
      have h1 : (orbitSet res.M_ext.φ d').image (fun u => u.1.1) = ((orbitSet res.M_ext.φ d').image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet T.emb.φ d).image (fun u => u.1.1) = ((orbitSet T.emb.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, h2, horb_eq]
  have hface_ext_iff : ∀ t : Tri V, t ∈ T_ext.innerFaces.erase (mkTri hne_xy hne_zx.symm hne_yz) ↔
      ∃ d : GraphDart T.G, ¬ T.emb.φ.SameCycle T.outerFaceDart d ∧ res.isIntDart d ∧
        T.emb.triOfFaceDart d (T.htri d) = t := by
    intro t; rw [Finset.mem_erase, T_ext.mem_innerFaces_iff]; constructor
    · rintro ⟨ht_ne, d, hnd, rfl⟩
      have hnot_cyc : ∀ i : Fin ([x, y, z] : List V).length,
          d.1 ≠ (([x, y, z] : List V).get (cycNext cyc3_len i), ([x, y, z] : List V).get i) := by
        intro ⟨i, hi⟩ hdi; apply ht_ne; apply Subtype.ext
        let d0 : GraphDart res.G_int := ⟨(y, x), res.hcyc_int ((hcyc_adj y x).mpr ⟨hne_xy.symm, by simp, by simp⟩)⟩
        have hφ0 : res.M_int.φ d0 = ⟨(x, z), res.hcyc_int ((hcyc_adj x z).mpr ⟨hne_zx.symm, by simp, by simp⟩)⟩ := Subtype.ext <| by
          have h := splitSep3_int_φ_eq T res ⟨0, by simp⟩ d0 (by rw [cyc3_next_0]; rfl)
          rw [cyc3_prev_0] at h; exact h
        have hφ1 : res.M_int.φ (res.M_int.φ d0) = ⟨(z, y), res.hcyc_int ((hcyc_adj z y).mpr ⟨hne_yz.symm, by simp, by simp⟩)⟩ := Subtype.ext <| by
          have h := splitSep3_int_φ_eq T res ⟨2, by simp⟩ (res.M_int.φ d0) (by rw [hφ0, cyc3_next_2]; rfl)
          rw [cyc3_prev_2] at h; exact h
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
        have hsc : res.M_int.φ.SameCycle d0 d := by
          rcases hi' with rfl | rfl | rfl
          · rw [cyc3_next_0] at hdi; have : d = d0 := Subtype.ext hdi; rw [this]
          · rw [cyc3_next_1] at hdi
            have : d = res.M_int.φ (res.M_int.φ d0) := Subtype.ext (by rw [hdi, hφ1]; rfl)
            rw [this]; exact ⟨2, rfl⟩
          · rw [cyc3_next_2] at hdi
            have : d = res.M_int.φ d0 := Subtype.ext (by rw [hdi, hφ0]; rfl)
            rw [this]; exact ⟨1, rfl⟩
        rw [T_ext.emb.triOfFaceDart_sameCycle (T_ext.htri d) (T_ext.htri d0) hsc.symm,
            res.M_int.triOfFaceDart_eq_mkTri, hφ0]
        change ({y, x, z} : Finset V) = {x, y, z}
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      have his_d := (res.hint_φ_old d hnot_cyc).2
      obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hint_orbit_eq ⟨d.1, res.hint_le d.2⟩ his_d
      have hdeq : d' = d := Subtype.ext hd'_val
      rw [hdeq] at horb_eq
      have hnd_T : ¬ T.emb.φ.SameCycle T.outerFaceDart ⟨d.1, res.hint_le d.2⟩ := by
        intro hsc; apply hnd
        have hm : (⟨d.1, res.hint_le d.2⟩ : GraphDart T.G).1 ∈ (orbitSet T.emb.φ T.outerFaceDart).image (fun u => u.1) :=
          Finset.mem_image_of_mem _ (mem_orbitSet.mpr hsc)
        obtain ⟨d0', hd0'_val, _, horb0⟩ := res.hint_orbit_eq T.outerFaceDart hout_int
        have hd0_eq : d0' = T_ext.outerFaceDart := Subtype.ext hd0'_val
        rw [hd0_eq] at horb0; rw [← horb0] at hm
        rcases Finset.mem_image.mp hm with ⟨w, hw, hwd⟩
        have hwd' : w = d := Subtype.ext hwd
        exact hwd' ▸ mem_orbitSet.mp hw
      refine ⟨⟨d.1, res.hint_le d.2⟩, hnd_T, his_d, Subtype.ext ?_⟩
      change (orbitSet T.emb.φ _).image (fun u => u.1.1) = (orbitSet res.M_int.φ d).image (fun u => u.1.1)
      have h1 : (orbitSet res.M_int.φ d).image (fun u => u.1.1) = ((orbitSet res.M_int.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet T.emb.φ ⟨d.1, res.hint_le d.2⟩).image (fun u => u.1.1) = ((orbitSet T.emb.φ ⟨d.1, res.hint_le d.2⟩).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, h2, horb_eq]
    · rintro ⟨d, hnd_T, his_d, rfl⟩
      obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hint_orbit_eq d his_d
      have htri_eq : T_ext.emb.triOfFaceDart d' (T_ext.htri d') = T.emb.triOfFaceDart d (T.htri d) := by
        apply Subtype.ext
        change (orbitSet res.M_int.φ d').image (fun u => u.1.1) = (orbitSet T.emb.φ d).image (fun u => u.1.1)
        have h1 : (orbitSet res.M_int.φ d').image (fun u => u.1.1) = ((orbitSet res.M_int.φ d').image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
        have h2 : (orbitSet T.emb.φ d).image (fun u => u.1.1) = ((orbitSet T.emb.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
        rw [h1, h2, horb_eq]
      refine ⟨fun heq => hnot_face d (congrArg Subtype.val heq), d', ?_, htri_eq⟩
      intro hsc; apply hnd_T
      obtain ⟨d0', hd0'_val, _, horb0⟩ := res.hint_orbit_eq T.outerFaceDart hout_int
      have hd0_eq : d0' = T_ext.outerFaceDart := Subtype.ext hd0'_val
      rw [hd0_eq] at horb0
      have hm : d'.1 ∈ (orbitSet T_ext.emb.φ T_ext.outerFaceDart).image (fun u => u.1) :=
        Finset.mem_image_of_mem _ (mem_orbitSet.mpr hsc)
      rw [horb0] at hm
      rcases Finset.mem_image.mp hm with ⟨w, hw, hwd⟩
      have hwd' : w = d := Subtype.ext (hwd.trans hd'_val)
      exact hwd' ▸ mem_orbitSet.mp hw
  have hfaces_disj : Disjoint (T_ext.innerFaces.erase (mkTri hne_xy hne_zx.symm hne_yz)) T_int.innerFaces := by
    rw [Finset.disjoint_left]
    intro t htE htI
    rcases (hface_ext_iff t).mp htE with ⟨d1, _, _, rfl⟩
    have hsub : (T.emb.triOfFaceDart d1 (T.htri d1)).1 ⊆ {x, y, z} := by
      intro v hv
      have h1 : v ∈ T_ext.verts := T_ext.innerFace_subset_verts (Finset.mem_of_mem_erase htE) hv
      have h2 : v ∈ T_int.verts := T_int.innerFace_subset_verts htI hv
      rw [← hC_finset, ← res.hverts_inter]
      exact Finset.mem_inter.mpr ⟨h1, h2⟩
    have heq_xyz : (T.emb.triOfFaceDart d1 (T.htri d1)).1 = {x, y, z} :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [(T.emb.triOfFaceDart d1 (T.htri d1)).2,
            Finset.card_insert_of_notMem (by simp [hne_xy, hne_zx.symm]), Finset.card_pair hne_yz])
    exact hnot_face d1 heq_xyz
  have hfaces_union : (T_ext.innerFaces.erase (mkTri hne_xy hne_zx.symm hne_yz)) ∪ T_int.innerFaces = T.innerFaces := by
    ext t; simp only [Finset.mem_union, hface_ext_iff, hface_int_iff, T.mem_innerFaces_iff]
    constructor
    · rintro (⟨d, hnd, _, rfl⟩ | ⟨d, hnot_d, rfl⟩)
      · exact ⟨d, hnd, rfl⟩
      · refine ⟨d, ?_, rfl⟩
        intro hsc
        have : res.isIntDart d := by
          obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq; clear hsc hnot_d
          induction k with
          | zero => exact hout_int
          | succ m ihm => rw [pow_succ', Perm.mul_apply]; exact (res.hisInt_φ _).mpr ihm
        exact hnot_d this
    · rintro ⟨d, hnd, rfl⟩
      by_cases hi : res.isIntDart d
      · left; exact ⟨d, hnd, hi, rfl⟩
      · right; exact ⟨d, hi, rfl⟩
  exact
    { T_ext := T_ext
      T_int := T_int
      hext_outerA := rfl
      hext_outerB := rfl
      hext_outerC := rfl
      hint_outer_set := by
        ext v; simp only [T_int, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      hext_le := res.hint_le
      hint_le := res.hext_le
      hsup := res.hsup
      hinf_adj := fun u v => by rw [res.hinf, hcyc_adj]
      hverts_union := res.hverts_union.trans T.hact
      hverts_inter := res.hverts_inter.trans hC_finset
      hsep_mem_ext := hsep_mem_ext
      hsep_not_mem_T := hsep_not_T
      hsep_not_mem_int := hsep_not_int
      hfaces_disj := hfaces_disj
      hfaces_union := hfaces_union
      hext_lt := hint_lt
      hint_lt := hext_lt }

private def splitSep3_caseExt
    (hxy : T.G.Adj x y) (hne_xy : x ≠ y) (hne_yz : y ≠ z) (hne_zx : z ≠ x)
    (hnot_face : ∀ d : GraphDart T.G, (T.emb.triOfFaceDart d (T.htri d)).1 ≠ {x, y, z})
    (hnodup : ([x, y, z] : List V).Nodup)
    (hadj : ∀ i : Fin ([x, y, z] : List V).length,
      T.G.Adj (([x, y, z] : List V).get i) (([x, y, z] : List V).get (cycNext cyc3_len i)))
    (res : UnzipCycleResult T.emb [x, y, z] cyc3_len hnodup hadj)
    (hout_ext : ¬ res.isIntDart T.outerFaceDart) :
    Sep3SplitResult T x y z hne_xy hne_zx.symm hne_yz := by
  have hC_finset : ([x, y, z] : List V).toFinset = {x, y, z} := by ext v; simp
  have hcyc_adj := cyc3_graph_adj_iff hne_xy hne_yz hne_zx hnodup
  have hint_tri := splitSep3_int_tri T hne_xy hne_yz hne_zx hnodup hadj res
  have hext_tri := splitSep3_ext_tri T hne_xy hne_yz hne_zx hnodup hadj res
  have hint_gt3 := splitSep3_int_gt3 T hxy hne_xy hne_yz hne_zx hnot_face hnodup hadj res
  have hext_gt3 := splitSep3_ext_gt3 T hxy hne_xy hne_yz hne_zx hnot_face hnodup hadj res
  have hint_lt : (by classical exact res.G_int.edgeFinset.card) < T.numEdges := by
    classical
    have hs := res.hedge_sum; simp only [List.length_cons, List.length_nil] at hs
    have hT : T.numEdges = T.G.edgeFinset.card := by simp [numEdges]
    rw [hT]; omega
  have hext_lt : (by classical exact res.G_ext.edgeFinset.card) < T.numEdges := by
    classical
    have hs := res.hedge_sum; simp only [List.length_cons, List.length_nil] at hs
    have hT : T.numEdges = T.G.edgeFinset.card := by simp [numEdges]
    rw [hT]; omega
  have hsep_not_T : mkTri hne_xy hne_zx.symm hne_yz ∉ T.innerFaces := by
    intro hmem; rcases (T.mem_innerFaces_iff _).mp hmem with ⟨d, _, heq⟩
    exact hnot_face d (congrArg Subtype.val heq)
  have hout_ac : res.G_ext.Adj T.outerA T.outerC :=
    (res.hG_ext_adj_iff _ _).mpr (Or.inl ⟨(T.G.adj_comm _ _).mp T.houter_ca, hout_ext⟩)
  have hout_cb_ext : ¬ res.isIntDart T.outerFaceDartCB := by
    have := mt (res.hisInt_φ T.outerFaceDart).mp hout_ext; rwa [T.outer_φ_ac] at this
  have hout_cb : res.G_ext.Adj T.outerC T.outerB :=
    (res.hG_ext_adj_iff _ _).mpr (Or.inl ⟨(T.G.adj_comm _ _).mp T.houter_bc, hout_cb_ext⟩)
  have hout_ba_ext : ¬ res.isIntDart T.outerFaceDartBA := by
    have := mt (res.hisInt_φ T.outerFaceDartCB).mp hout_cb_ext
    rwa [T.outer_φ_cb] at this
  have hout_ba : res.G_ext.Adj T.outerB T.outerA :=
    (res.hG_ext_adj_iff _ _).mpr (Or.inl ⟨(T.G.adj_comm _ _).mp T.houter_ab, hout_ba_ext⟩)
  let T_ext : PlanarTriangulation V :=
    { verts := GenusZeroMap.activeVerts res.G_ext
      G := res.G_ext
      hsupp := supportedOn_activeVerts res.G_ext
      emb := res.M_ext
      hact := rfl
      hconn := res.hext_conn
      htri := hext_tri
      outerA := T.outerA
      outerB := T.outerB
      outerC := T.outerC
      houter_ab := (res.G_ext.adj_comm _ _).mp hout_ba
      houter_bc := (res.G_ext.adj_comm _ _).mp hout_cb
      houter_ca := (res.G_ext.adj_comm _ _).mp hout_ac
      houter_φ := by
        apply Subtype.ext
        have hne_cyc : ∀ i : Fin ([x, y, z] : List V).length,
            (T.outerA, T.outerC) ≠ (([x, y, z] : List V).get i, ([x, y, z] : List V).get (cycNext cyc3_len i)) := by
          intro i heq
          have hd_eq : T.outerFaceDart =
              ⟨(([x, y, z] : List V).get i, ([x, y, z] : List V).get (cycNext cyc3_len i)), hadj i⟩ :=
            Subtype.ext heq
          exact hout_ext (hd_eq ▸ res.hisInt_cyc_fwd i)
        rw [(res.hext_φ_old ⟨(T.outerA, T.outerC), hout_ac⟩ hne_cyc).1]
        exact congrArg Subtype.val T.outer_φ_ac }
  let T_int : PlanarTriangulation V :=
    { verts := GenusZeroMap.activeVerts res.G_int
      G := res.G_int
      hsupp := supportedOn_activeVerts res.G_int
      emb := res.M_int
      hact := rfl
      hconn := res.hint_conn
      htri := hint_tri
      outerA := x
      outerB := y
      outerC := z
      houter_ab := res.hcyc_int ((hcyc_adj x y).mpr ⟨hne_xy, by simp, by simp⟩)
      houter_bc := res.hcyc_int ((hcyc_adj y z).mpr ⟨hne_yz, by simp, by simp⟩)
      houter_ca := res.hcyc_int ((hcyc_adj z x).mpr ⟨hne_zx, by simp, by simp⟩)
      houter_φ := Subtype.ext <| by
        have h := splitSep3_int_φ_eq T res ⟨2, by simp⟩
          ⟨(x, z), res.hcyc_int ((hcyc_adj x z).mpr ⟨hne_zx.symm, by simp, by simp⟩)⟩ (by rw [cyc3_next_2]; rfl)
        rw [cyc3_prev_2] at h; exact h }
  have hsep_mem_ext : mkTri hne_xy hne_zx.symm hne_yz ∈ T_ext.innerFaces := by
    rw [T_ext.mem_innerFaces_iff]
    let d_xy : GraphDart res.G_ext := ⟨(x, y), res.hcyc_ext ((hcyc_adj x y).mpr ⟨hne_xy, by simp, by simp⟩)⟩
    have hd_tri : (res.M_ext.triOfFaceDart d_xy (hext_tri d_xy)).1 = {x, y, z} := by
      rw [res.M_ext.triOfFaceDart_eq_mkTri]
      have hφ := splitSep3_ext_φ_eq T res ⟨0, by simp⟩ d_xy (by rw [cyc3_next_0]; rfl)
      rw [cyc3_next_0, cyc3_next_1] at hφ
      change ({x, y, (res.M_ext.φ d_xy).1.2} : Finset V) = {x, y, z}
      rw [hφ]; rfl
    have hnd : ¬ T_ext.emb.φ.SameCycle T_ext.outerFaceDart d_xy := by
      intro hsc
      have htri_eq := congrArg Subtype.val (T_ext.emb.triOfFaceDart_sameCycle (T_ext.htri _) (T_ext.htri _) hsc)
      rw [hd_tri, T_ext.outerTri_eq_triOfFaceDart] at htri_eq
      exact hnot_face T.outerFaceDart (by rw [T.outerTri_eq_triOfFaceDart]; exact htri_eq)
    exact ⟨d_xy, hnd, Subtype.ext hd_tri⟩
  have hsep_not_int : mkTri hne_xy hne_zx.symm hne_yz ∉ T_int.innerFaces := by
    have htri_eq : T_int.outerTri = mkTri hne_xy hne_zx.symm hne_yz := rfl
    rw [← htri_eq]
    exact T_int.outerTri_not_mem_innerFaces_of_gt_three hint_gt3
  have hface_int_iff : ∀ t : Tri V, t ∈ T_int.innerFaces ↔
      ∃ d : GraphDart T.G, res.isIntDart d ∧ T.emb.triOfFaceDart d (T.htri d) = t := by
    intro t; rw [T_int.mem_innerFaces_iff]; constructor
    · rintro ⟨d, hnd, rfl⟩
      have hnot_cyc : ∀ i : Fin ([x, y, z] : List V).length,
          d.1 ≠ (([x, y, z] : List V).get (cycNext cyc3_len i), ([x, y, z] : List V).get i) := by
        intro ⟨i, hi⟩ hdi; apply hnd
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
        rcases hi' with rfl | rfl | rfl
        · rw [cyc3_next_0] at hdi
          have hφ2 : T_int.emb.φ (T_int.emb.φ T_int.outerFaceDart) = d := Subtype.ext <| by
            have h := splitSep3_int_φ_eq T res ⟨1, by simp⟩ (T_int.emb.φ T_int.outerFaceDart) (by rw [T_int.outer_φ_ac, cyc3_next_1]; rfl)
            rw [cyc3_prev_1] at h; exact h.trans hdi.symm
          exact ⟨2, by change (T_int.emb.φ * T_int.emb.φ) _ = _; exact hφ2⟩
        · rw [cyc3_next_1] at hdi
          have hφ0 : T_int.emb.φ T_int.outerFaceDart = d := Subtype.ext <| by
            have h := splitSep3_int_φ_eq T res ⟨2, by simp⟩ T_int.outerFaceDart (by rw [cyc3_next_2]; rfl)
            rw [cyc3_prev_2] at h; exact h.trans hdi.symm
          exact ⟨1, hφ0⟩
        · rw [cyc3_next_2] at hdi; have : d = T_int.outerFaceDart := Subtype.ext hdi; rw [this]
      have his_d := (res.hint_φ_old d hnot_cyc).2
      obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hint_orbit_eq ⟨d.1, res.hint_le d.2⟩ his_d
      have hdeq : d' = d := Subtype.ext hd'_val
      rw [hdeq] at horb_eq
      refine ⟨⟨d.1, res.hint_le d.2⟩, his_d, Subtype.ext ?_⟩
      change (orbitSet T.emb.φ _).image (fun u => u.1.1) = (orbitSet res.M_int.φ d).image (fun u => u.1.1)
      have h1 : (orbitSet res.M_int.φ d).image (fun u => u.1.1) = ((orbitSet res.M_int.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet T.emb.φ ⟨d.1, res.hint_le d.2⟩).image (fun u => u.1.1) = ((orbitSet T.emb.φ ⟨d.1, res.hint_le d.2⟩).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, h2, horb_eq]
    · rintro ⟨d, his_d, rfl⟩
      obtain ⟨d', _, hd'_ne, horb_eq⟩ := res.hint_orbit_eq d his_d
      have hnd : ¬ T_int.emb.φ.SameCycle T_int.outerFaceDart d' := by
        intro hsc
        rcases (T_int.outerFaceOrbit_mem_iff d').mp (mem_orbitSet.mpr hsc) with rfl | rfl | rfl
        · exact hd'_ne ⟨2, by simp⟩ (by rw [cyc3_next_2]; rfl)
        · exact hd'_ne ⟨1, by simp⟩ (by rw [cyc3_next_1]; rfl)
        · exact hd'_ne ⟨0, by simp⟩ (by rw [cyc3_next_0]; rfl)
      refine ⟨d', hnd, Subtype.ext ?_⟩
      change (orbitSet res.M_int.φ d').image (fun u => u.1.1) = (orbitSet T.emb.φ d).image (fun u => u.1.1)
      have h1 : (orbitSet res.M_int.φ d').image (fun u => u.1.1) = ((orbitSet res.M_int.φ d').image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet T.emb.φ d).image (fun u => u.1.1) = ((orbitSet T.emb.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, h2, horb_eq]
  have hface_ext_iff : ∀ t : Tri V, t ∈ T_ext.innerFaces.erase (mkTri hne_xy hne_zx.symm hne_yz) ↔
      ∃ d : GraphDart T.G, ¬ T.emb.φ.SameCycle T.outerFaceDart d ∧ ¬ res.isIntDart d ∧
        T.emb.triOfFaceDart d (T.htri d) = t := by
    intro t; rw [Finset.mem_erase, T_ext.mem_innerFaces_iff]; constructor
    · rintro ⟨ht_ne, d, hnd, rfl⟩
      have hnot_cyc : ∀ i : Fin ([x, y, z] : List V).length,
          d.1 ≠ (([x, y, z] : List V).get i, ([x, y, z] : List V).get (cycNext cyc3_len i)) := by
        intro ⟨i, hi⟩ hdi; apply ht_ne; apply Subtype.ext
        let d0 : GraphDart res.G_ext := ⟨(x, y), res.hcyc_ext ((hcyc_adj x y).mpr ⟨hne_xy, by simp, by simp⟩)⟩
        have hφ0 : res.M_ext.φ d0 = ⟨(y, z), res.hcyc_ext ((hcyc_adj y z).mpr ⟨hne_yz, by simp, by simp⟩)⟩ := Subtype.ext <| by
          have h := splitSep3_ext_φ_eq T res ⟨0, by simp⟩ d0 (by rw [cyc3_next_0]; rfl)
          rw [cyc3_next_0, cyc3_next_1] at h; exact h
        have hφ1 : res.M_ext.φ (res.M_ext.φ d0) = ⟨(z, x), res.hcyc_ext ((hcyc_adj z x).mpr ⟨hne_zx, by simp, by simp⟩)⟩ := Subtype.ext <| by
          have h := splitSep3_ext_φ_eq T res ⟨1, by simp⟩ (res.M_ext.φ d0) (by rw [hφ0, cyc3_next_1]; rfl)
          rw [cyc3_next_1, cyc3_next_2] at h; exact h
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
        have hsc : res.M_ext.φ.SameCycle d0 d := by
          rcases hi' with rfl | rfl | rfl
          · rw [cyc3_next_0] at hdi; have : d = d0 := Subtype.ext hdi; rw [this]
          · rw [cyc3_next_1] at hdi
            have : d = res.M_ext.φ d0 := Subtype.ext (by rw [hdi, hφ0]; rfl)
            rw [this]; exact ⟨1, rfl⟩
          · rw [cyc3_next_2] at hdi
            have : d = res.M_ext.φ (res.M_ext.φ d0) := Subtype.ext (by rw [hdi, hφ1]; rfl)
            rw [this]; exact ⟨2, rfl⟩
        rw [T_ext.emb.triOfFaceDart_sameCycle (T_ext.htri d) (T_ext.htri d0) hsc.symm,
            res.M_ext.triOfFaceDart_eq_mkTri, hφ0]
        rfl
      have hnot_d := (res.hext_φ_old d hnot_cyc).2
      obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hext_orbit_eq ⟨d.1, res.hext_le d.2⟩ hnot_d
      have hdeq : d' = d := Subtype.ext hd'_val
      rw [hdeq] at horb_eq
      have hnd_T : ¬ T.emb.φ.SameCycle T.outerFaceDart ⟨d.1, res.hext_le d.2⟩ := by
        intro hsc; apply hnd
        have hm : (⟨d.1, res.hext_le d.2⟩ : GraphDart T.G).1 ∈ (orbitSet T.emb.φ T.outerFaceDart).image (fun u => u.1) :=
          Finset.mem_image_of_mem _ (mem_orbitSet.mpr hsc)
        obtain ⟨d0', hd0'_val, _, horb0⟩ := res.hext_orbit_eq T.outerFaceDart hout_ext
        have hd0_eq : d0' = T_ext.outerFaceDart := Subtype.ext hd0'_val
        rw [hd0_eq] at horb0; rw [← horb0] at hm
        rcases Finset.mem_image.mp hm with ⟨w, hw, hwd⟩
        have hwd' : w = d := Subtype.ext hwd
        exact hwd' ▸ mem_orbitSet.mp hw
      refine ⟨⟨d.1, res.hext_le d.2⟩, hnd_T, hnot_d, Subtype.ext ?_⟩
      change (orbitSet T.emb.φ _).image (fun u => u.1.1) = (orbitSet res.M_ext.φ d).image (fun u => u.1.1)
      have h1 : (orbitSet res.M_ext.φ d).image (fun u => u.1.1) = ((orbitSet res.M_ext.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      have h2 : (orbitSet T.emb.φ ⟨d.1, res.hext_le d.2⟩).image (fun u => u.1.1) = ((orbitSet T.emb.φ ⟨d.1, res.hext_le d.2⟩).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [h1, h2, horb_eq]
    · rintro ⟨d, hnd_T, hnot_d, rfl⟩
      obtain ⟨d', hd'_val, _, horb_eq⟩ := res.hext_orbit_eq d hnot_d
      have htri_eq : T_ext.emb.triOfFaceDart d' (T_ext.htri d') = T.emb.triOfFaceDart d (T.htri d) := by
        apply Subtype.ext
        change (orbitSet res.M_ext.φ d').image (fun u => u.1.1) = (orbitSet T.emb.φ d).image (fun u => u.1.1)
        have h1 : (orbitSet res.M_ext.φ d').image (fun u => u.1.1) = ((orbitSet res.M_ext.φ d').image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
        have h2 : (orbitSet T.emb.φ d).image (fun u => u.1.1) = ((orbitSet T.emb.φ d).image (fun u => u.1)).image Prod.fst := by rw [Finset.image_image]; rfl
        rw [h1, h2, horb_eq]
      refine ⟨fun heq => hnot_face d (congrArg Subtype.val heq), d', ?_, htri_eq⟩
      intro hsc; apply hnd_T
      obtain ⟨d0', hd0'_val, _, horb0⟩ := res.hext_orbit_eq T.outerFaceDart hout_ext
      have hd0_eq : d0' = T_ext.outerFaceDart := Subtype.ext hd0'_val
      rw [hd0_eq] at horb0
      have hm : d'.1 ∈ (orbitSet T_ext.emb.φ T_ext.outerFaceDart).image (fun u => u.1) :=
        Finset.mem_image_of_mem _ (mem_orbitSet.mpr hsc)
      rw [horb0] at hm
      rcases Finset.mem_image.mp hm with ⟨w, hw, hwd⟩
      have hwd' : w = d := Subtype.ext (hwd.trans hd'_val)
      exact hwd' ▸ mem_orbitSet.mp hw
  have hfaces_disj : Disjoint (T_ext.innerFaces.erase (mkTri hne_xy hne_zx.symm hne_yz)) T_int.innerFaces := by
    rw [Finset.disjoint_left]
    intro t htE htI
    rcases (hface_ext_iff t).mp htE with ⟨d1, _, _, rfl⟩
    have hsub : (T.emb.triOfFaceDart d1 (T.htri d1)).1 ⊆ {x, y, z} := by
      intro v hv
      have h1 : v ∈ T_ext.verts := T_ext.innerFace_subset_verts (Finset.mem_of_mem_erase htE) hv
      have h2 : v ∈ T_int.verts := T_int.innerFace_subset_verts htI hv
      rw [← hC_finset, ← res.hverts_inter]
      exact Finset.mem_inter.mpr ⟨h2, h1⟩
    have heq_xyz : (T.emb.triOfFaceDart d1 (T.htri d1)).1 = {x, y, z} :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [(T.emb.triOfFaceDart d1 (T.htri d1)).2,
            Finset.card_insert_of_notMem (by simp [hne_xy, hne_zx.symm]), Finset.card_pair hne_yz])
    exact hnot_face d1 heq_xyz
  have hfaces_union : (T_ext.innerFaces.erase (mkTri hne_xy hne_zx.symm hne_yz)) ∪ T_int.innerFaces = T.innerFaces := by
    ext t; simp only [Finset.mem_union, hface_ext_iff, hface_int_iff, T.mem_innerFaces_iff]
    constructor
    · rintro (⟨d, hnd, _, rfl⟩ | ⟨d, his_d, rfl⟩)
      · exact ⟨d, hnd, rfl⟩
      · refine ⟨d, ?_, rfl⟩
        intro hsc
        have : ¬ res.isIntDart d := by
          obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq; clear hsc his_d
          induction k with
          | zero => exact hout_ext
          | succ m ihm =>
            rw [pow_succ', Perm.mul_apply]
            intro h; exact ihm ((res.hisInt_φ _).mp h)
        exact this his_d
    · rintro ⟨d, hnd, rfl⟩
      by_cases hi : res.isIntDart d
      · right; exact ⟨d, hi, rfl⟩
      · left; exact ⟨d, hnd, hi, rfl⟩
  exact
    { T_ext := T_ext
      T_int := T_int
      hext_outerA := rfl
      hext_outerB := rfl
      hext_outerC := rfl
      hint_outer_set := rfl
      hext_le := res.hext_le
      hint_le := res.hint_le
      hsup := by rw [sup_comm, res.hsup]
      hinf_adj := fun u v => by rw [inf_comm, res.hinf, hcyc_adj]
      hverts_union := (Finset.union_comm _ _).trans (res.hverts_union.trans T.hact)
      hverts_inter := (Finset.inter_comm _ _).trans (res.hverts_inter.trans hC_finset)
      hsep_mem_ext := hsep_mem_ext
      hsep_not_mem_T := hsep_not_T
      hsep_not_mem_int := hsep_not_int
      hfaces_disj := hfaces_disj
      hfaces_union := hfaces_union
      hext_lt := hext_lt
      hint_lt := hint_lt }

end SplitSep3Helpers

/-- **Separating 3-Cycle Splitting Theorem**:
Given any separating 3-cycle `(x, y, z)` in `T : PlanarTriangulation V`, splits `T` via `unzipCycle`
into `T_ext` and `T_int` with strictly fewer edges and exact vertex / edge / inner-face partitions! -/
def splitSeparatingTriangle {x y z : V} (hsep : T.IsSeparating3Cycle x y z) :
    Sep3SplitResult T x y z (T.G.ne_of_adj hsep.1) (T.G.ne_of_adj hsep.2.2.1).symm (T.G.ne_of_adj hsep.2.1) := by
  classical
  rcases hsep with ⟨hxy, hyz, hzx, hnot_face⟩
  have hne_xy : x ≠ y := T.G.ne_of_adj hxy
  have hne_yz : y ≠ z := T.G.ne_of_adj hyz
  have hne_zx : z ≠ x := T.G.ne_of_adj hzx
  have hnodup : ([x, y, z] : List V).Nodup := by simp [hne_xy, hne_yz, hne_zx.symm]
  have hadj := cyc3_adj T hxy hyz hzx
  let res := T.emb.unzipCycle T.hconn_active [x, y, z] cyc3_len hnodup hadj
  by_cases hout_int : res.isIntDart T.outerFaceDart
  · exact splitSep3_caseInt T hxy hne_xy hne_yz hne_zx hnot_face hnodup hadj res hout_int
  · exact splitSep3_caseExt T hxy hne_xy hne_yz hne_zx hnot_face hnodup hadj res hout_int

end PlanarTriangulation

/-- **Planar Triangulation Wrapper (`triangulatePlanarMap`)**:
Every finite simple planar graph `G` on `|V| ≥ 3` vertices is a subgraph of a `PlanarTriangulation V`
whose vertex set is `Finset.univ`. -/
theorem triangulatePlanarMap {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hG : IsPlanar G) :
    ∃ T : PlanarTriangulation V, T.verts = Finset.univ ∧ G ≤ T.G := by
  obtain ⟨H, M, hle, hconn, htri⟩ := triangulateGenusZeroMap hcard hG
  have hact : GenusZeroMap.activeVerts H = Finset.univ := by
    ext v; simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hex : ∃ w : V, w ≠ v := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {v} := fun x _ => by simp [hall x]
      have : Fintype.card V ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    rcases hex with ⟨w, hwv⟩
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact (hwv rfl).elim
    | @cons _ b _ hvb _ => exact ⟨b, hvb⟩
  -- Pick any dart `d₀` of `H` to define the outer face `(d₀.1.1, (M.φ d₀).1.2, d₀.1.2)`!
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hv₀ : v₀ ∈ GenusZeroMap.activeVerts H := hact ▸ Finset.mem_univ v₀
  simp only [GenusZeroMap.activeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
  rcases hv₀ with ⟨v₁, hv01⟩
  let d₀ : GraphDart H := ⟨(v₀, v₁), hv01⟩
  have hp := M.triFace_props d₀ (htri d₀)
  let a := d₀.1.1
  let c := d₀.1.2
  let b := (M.φ d₀).1.2
  have hab : H.Adj a b := (H.adj_comm _ _).mp hp.2.2.2.2.2.1
  have hbc : H.Adj b c := (H.adj_comm _ _).mp hp.2.2.2.2.1
  have hca : H.Adj c a := (H.adj_comm _ _).mp hp.2.2.2.1
  refine ⟨{
    verts := Finset.univ
    G := H
    hsupp := fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    emb := M
    hact := hact
    hconn := fun u _ v _ => hconn u v
    htri := htri
    outerA := a
    outerB := b
    outerC := c
    houter_ab := hab
    houter_bc := hbc
    houter_ca := hca
    houter_φ := Subtype.ext hp.2.2.2.2.2.2.1 }, rfl, hle⟩

end PlanarTriangulationDef

end

end OuterplanarPartition
