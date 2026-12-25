import OuterplanarPartition.WTriangulation

/-!
# Stellation Graphs and Extendable Bipartitions

This module formalizes the stellation `G*` of a plane graph `G` with respect to a set of inner
triangular faces `faces : Finset (Tri V)`, and the `ExtendableStellation` invariant used across
Properties 13, 14, and 17 of Daniel Gonçalves's proof:

1. `StellVert V := V ⊕ Tri V` (`origVert := Sum.inl`, `fVert := Sum.inr`).
2. `stellVerts verts faces : Finset (StellVert V)`.
3. `stellationGraph G faces : SimpleGraph (StellVert V)`.
4. `ExtendableStellation G verts faces A B`: disjoint edge bipartition `A ⊔ B = stellationGraph G faces`
   supported on `stellVerts verts faces`, where every f-vertex `f ∈ faces` has degree split
   `(2, 1)` or `(1, 2)` and its two same-color neighbors are joined by an edge of that color.
5. Combination lemmas (`symm`, `of_union`, `of_union_drop_shared`) and f-vertex stripping
   (`stripFVerts`, `IsOuterplanar.stripFVerts`) for extracting outerplanar partitions of `G`.
-/

namespace OuterplanarPartition

open SimpleGraph

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Vertices of the stellation `G*`: original vertices `V` plus face-vertices `Tri V`. -/
abbrev StellVert (V : Type*) [DecidableEq V] := V ⊕ Tri V

/-- Embedding of an original vertex into `StellVert V`. -/
abbrev origVert (v : V) : StellVert V := Sum.inl v

/-- Embedding of an inner triangular face as an f-vertex in `StellVert V`. -/
abbrev fVert (f : Tri V) : StellVert V := Sum.inr f

/-- Active vertex set of the stellation `G*`: `origVert '' verts ∪ fVert '' faces`. -/
def stellVerts (verts : Finset V) (faces : Finset (Tri V)) : Finset (StellVert V) :=
  verts.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ faces.map ⟨Sum.inr, Sum.inr_injective⟩

@[simp]
lemma origVert_mem_stellVerts {verts : Finset V} {faces : Finset (Tri V)} {v : V} :
    origVert v ∈ stellVerts verts faces ↔ v ∈ verts := by
  simp [stellVerts]

@[simp]
lemma fVert_mem_stellVerts {verts : Finset V} {faces : Finset (Tri V)} {f : Tri V} :
    fVert f ∈ stellVerts verts faces ↔ f ∈ faces := by
  simp [stellVerts]

lemma stellVerts_union (v1 v2 : Finset V) (f1 f2 : Finset (Tri V)) :
    stellVerts v1 f1 ∪ stellVerts v2 f2 = stellVerts (v1 ∪ v2) (f1 ∪ f2) := by
  ext x
  cases x <;> simp [stellVerts]

lemma stellVerts_inter (v1 v2 : Finset V) (f1 f2 : Finset (Tri V)) :
    stellVerts v1 f1 ∩ stellVerts v2 f2 = stellVerts (v1 ∩ v2) (f1 ∩ f2) := by
  ext x
  cases x <;> simp [stellVerts]

lemma stellVerts_inter_of_disj_faces {v1 v2 : Finset V} {f1 f2 : Finset (Tri V)}
    (hdisj : Disjoint f1 f2) :
    stellVerts v1 f1 ∩ stellVerts v2 f2 = (v1 ∩ v2).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext x
  cases x with
  | inl v => simp [stellVerts]
  | inr f =>
    simp only [Finset.mem_inter, fVert_mem_stellVerts, Finset.mem_map, Function.Embedding.coeFn_mk,
      reduceCtorEq, and_false, exists_false, iff_false, not_and]
    exact fun hf1 hf2 => Finset.disjoint_left.mp hdisj hf1 hf2

lemma stellVerts_mono {v1 v2 : Finset V} {f1 f2 : Finset (Tri V)}
    (hv : v1 ⊆ v2) (hf : f1 ⊆ f2) : stellVerts v1 f1 ⊆ stellVerts v2 f2 := by
  intro x hx
  cases x with
  | inl v => simp only [origVert_mem_stellVerts] at hx ⊢; exact hv hx
  | inr f => simp only [fVert_mem_stellVerts] at hx ⊢; exact hf hx

/-- The stellation graph `G*` obtained from `G` by inserting an f-vertex `fVert f` adjacent to
all three vertices of `f` for each inner triangular face `f ∈ faces`. -/
def stellationGraph (G : SimpleGraph V) (faces : Finset (Tri V)) : SimpleGraph (StellVert V) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr f => f ∈ faces ∧ u ∈ f.1
    | Sum.inr f, Sum.inl u => f ∈ faces ∧ u ∈ f.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> first | exact (G.adj_comm _ _).mp h | exact h⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr _ => exact h⟩

@[simp]
lemma stellationGraph_adj_orig_orig (G : SimpleGraph V) (faces : Finset (Tri V)) (u v : V) :
    (stellationGraph G faces).Adj (origVert u) (origVert v) ↔ G.Adj u v := Iff.rfl

@[simp]
lemma stellationGraph_adj_orig_f (G : SimpleGraph V) (faces : Finset (Tri V)) (u : V) (f : Tri V) :
    (stellationGraph G faces).Adj (origVert u) (fVert f) ↔ f ∈ faces ∧ u ∈ f.1 := Iff.rfl

@[simp]
lemma stellationGraph_adj_f_orig (G : SimpleGraph V) (faces : Finset (Tri V)) (f : Tri V) (u : V) :
    (stellationGraph G faces).Adj (fVert f) (origVert u) ↔ f ∈ faces ∧ u ∈ f.1 := Iff.rfl

@[simp]
lemma stellationGraph_adj_f_f (G : SimpleGraph V) (faces : Finset (Tri V)) (f1 f2 : Tri V) :
    (stellationGraph G faces).Adj (fVert f1) (fVert f2) ↔ False := Iff.rfl

lemma stellationGraph_sup (G1 G2 : SimpleGraph V) (f1 f2 : Finset (Tri V)) :
    stellationGraph G1 f1 ⊔ stellationGraph G2 f2 = stellationGraph (G1 ⊔ G2) (f1 ∪ f2) := by
  ext x y
  cases x <;> cases y <;> simp only [SimpleGraph.sup_adj, stellationGraph, Finset.mem_union] <;> tauto

lemma stellationGraph_supportedOn {G : SimpleGraph V} {verts : Finset V} {faces : Finset (Tri V)}
    (hG : SupportedOn G verts) (hf : ∀ f ∈ faces, f.1 ⊆ verts) :
    SupportedOn (stellationGraph G faces) (stellVerts verts faces : Set (StellVert V)) := by
  intro x y hxy
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      have ⟨hu, hv⟩ := hG hxy
      exact ⟨by simpa using hu, by simpa using hv⟩
    | inr f =>
      rcases hxy with ⟨hfm, huf⟩
      exact ⟨by simpa using hf f hfm huf, by simpa using hfm⟩
  | inr f =>
    cases y with
    | inl u =>
      rcases hxy with ⟨hfm, huf⟩
      exact ⟨by simpa using hfm, by simpa using hf f hfm huf⟩
    | inr _ => exact hxy.elim

/-- Single undirected edge graph `{u, v}` on any vertex type `α`. -/
def singleEdgeGraph {α : Type*} (u v : α) : SimpleGraph α where
  Adj x y := u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, h⟩ => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl⟩

lemma singleEdgeGraph_adj_iff {α : Type*} {u v : α} (hne : u ≠ v) (x y : α) :
    (singleEdgeGraph u v).Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
  ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩

lemma singleEdgeGraph_self_adj {α : Type*} {u v : α} (hne : u ≠ v) :
    (singleEdgeGraph u v).Adj u v :=
  ⟨hne, Or.inl ⟨rfl, rfl⟩⟩

lemma singleEdgeGraph_comm {α : Type*} (u v : α) :
    singleEdgeGraph u v = singleEdgeGraph v u := by
  ext x y
  simp only [singleEdgeGraph]
  constructor
  · rintro ⟨hne, h⟩; exact ⟨hne.symm, h.symm⟩
  · rintro ⟨hne, h⟩; exact ⟨hne.symm, h.symm⟩

lemma singleEdgeGraph_supportedOn {α : Type*} {u v : α} {S : Set α} (hu : u ∈ S) (hv : v ∈ S) :
    SupportedOn (singleEdgeGraph u v) S := by
  intro x y ⟨_, h⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hv⟩
  · exact ⟨hv, hu⟩

/-- **Extendable Stellation Invariant**:
`(A, B)` is an extendable edge bipartition of `stellationGraph G faces` supported on
`stellVerts verts faces`:
- `Disjoint A B` and `A ⊔ B = stellationGraph G faces`,
- both `A` and `B` are supported on `stellVerts verts faces`,
- every f-vertex `f ∈ faces` has 2 neighbors in one color (joined by an edge of that same color)
  and 1 neighbor in the other color. -/
structure ExtendableStellation (G : SimpleGraph V) (verts : Finset V) (faces : Finset (Tri V))
    (A B : SimpleGraph (StellVert V)) : Prop where
  hdisj : Disjoint A B
  hpart : A ⊔ B = stellationGraph G faces
  hsuppA : SupportedOn A (stellVerts verts faces : Set (StellVert V))
  hsuppB : SupportedOn B (stellVerts verts faces : Set (StellVert V))
  hext : ∀ f ∈ faces, ∃ u v w : V,
    f.1 = {u, v, w} ∧ u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
    ((A.Adj (fVert f) (origVert u) ∧ A.Adj (fVert f) (origVert v) ∧
      B.Adj (fVert f) (origVert w) ∧ A.Adj (origVert u) (origVert v)) ∨
     (B.Adj (fVert f) (origVert u) ∧ B.Adj (fVert f) (origVert v) ∧
      A.Adj (fVert f) (origVert w) ∧ B.Adj (origVert u) (origVert v)))

namespace ExtendableStellation

lemma symm {G : SimpleGraph V} {verts : Finset V} {faces : Finset (Tri V)}
    {A B : SimpleGraph (StellVert V)} (h : ExtendableStellation G verts faces A B) :
    ExtendableStellation G verts faces B A where
  hdisj := h.hdisj.symm
  hpart := by rw [sup_comm, h.hpart]
  hsuppA := h.hsuppB
  hsuppB := h.hsuppA
  hext f hf := by
    obtain ⟨u, v, w, htri, huv, hvw, hwu, hcase⟩ := h.hext f hf
    exact ⟨u, v, w, htri, huv, hvw, hwu, hcase.symm⟩

lemma le_stellation_left {G : SimpleGraph V} {verts : Finset V} {faces : Finset (Tri V)}
    {A B : SimpleGraph (StellVert V)} (h : ExtendableStellation G verts faces A B) :
    A ≤ stellationGraph G faces := by
  rw [← h.hpart]; exact le_sup_left

lemma le_stellation_right {G : SimpleGraph V} {verts : Finset V} {faces : Finset (Tri V)}
    {A B : SimpleGraph (StellVert V)} (h : ExtendableStellation G verts faces A B) :
    B ≤ stellationGraph G faces := by
  rw [← h.hpart]; exact le_sup_right

lemma not_adj_right_of_left {G : SimpleGraph V} {verts : Finset V} {faces : Finset (Tri V)}
    {A B : SimpleGraph (StellVert V)} (h : ExtendableStellation G verts faces A B)
    {x y : StellVert V} (hA : A.Adj x y) : ¬ B.Adj x y := fun hB =>
  (disjoint_iff_inf_le.mp h.hdisj) ⟨hA, hB⟩

lemma not_adj_left_of_right {G : SimpleGraph V} {verts : Finset V} {faces : Finset (Tri V)}
    {A B : SimpleGraph (StellVert V)} (h : ExtendableStellation G verts faces A B)
    {x y : StellVert V} (hB : B.Adj x y) : ¬ A.Adj x y := fun hA =>
  (disjoint_iff_inf_le.mp h.hdisj) ⟨hA, hB⟩

lemma adj_orig_iff_not_right {G : SimpleGraph V} {verts : Finset V} {faces : Finset (Tri V)}
    {A B : SimpleGraph (StellVert V)} (h : ExtendableStellation G verts faces A B)
    {u v : V} (hG : G.Adj u v) :
    A.Adj (origVert u) (origVert v) ↔ ¬ B.Adj (origVert u) (origVert v) := by
  constructor
  · exact h.not_adj_right_of_left
  · intro hnot
    have hsup : (A ⊔ B).Adj (origVert u) (origVert v) := h.hpart.symm ▸ hG
    rcases hsup with hA | hB
    · exact hA
    · exact (hnot hB).elim

/-- Combine two extendable stellations on face-disjoint subgraphs `(G1, verts1, faces1)` and
`(G2, verts2, faces2)` whenever `A1, B1` and `A2, B2` agree on all shared original edges. -/
lemma of_union
    {G1 G2 G : SimpleGraph V} {v1 v2 verts : Finset V} {f1 f2 faces : Finset (Tri V)}
    {A1 B1 A2 B2 : SimpleGraph (StellVert V)}
    (h1 : ExtendableStellation G1 v1 f1 A1 B1)
    (h2 : ExtendableStellation G2 v2 f2 A2 B2)
    (hG : G1 ⊔ G2 = G)
    (hv : v1 ∪ v2 = verts)
    (hf_disj : Disjoint f1 f2)
    (hf_union : f1 ∪ f2 = faces)
    (hagree : ∀ u v : V, G1.Adj u v → G2.Adj u v →
      (A1.Adj (origVert u) (origVert v) ↔ A2.Adj (origVert u) (origVert v))) :
    ExtendableStellation G verts faces (A1 ⊔ A2) (B1 ⊔ B2) := by
  have hdisj : Disjoint (A1 ⊔ A2) (B1 ⊔ B2) := by
    rw [disjoint_iff_inf_le]
    intro x y ⟨hA, hB⟩
    have hdisj12 : ∀ a b : StellVert V, A1.Adj a b → B2.Adj a b → False := by
      intro a b hA1 hB2
      have hs1 := h1.le_stellation_left hA1
      have hs2 := h2.le_stellation_right hB2
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          have hA2 : A2.Adj (origVert u) (origVert v) := (hagree u v hs1 hs2).mp hA1
          exact h2.not_adj_right_of_left hA2 hB2
        | inr f => exact Finset.disjoint_left.mp hf_disj hs1.1 hs2.1
      | inr f =>
        cases b with
        | inl u => exact Finset.disjoint_left.mp hf_disj hs1.1 hs2.1
        | inr _ => exact hs1
    have hdisj21 : ∀ a b : StellVert V, A2.Adj a b → B1.Adj a b → False := by
      intro a b hA2 hB1
      have hs2 := h2.le_stellation_left hA2
      have hs1 := h1.le_stellation_right hB1
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          have hA1 : A1.Adj (origVert u) (origVert v) := (hagree u v hs1 hs2).mpr hA2
          exact h1.not_adj_right_of_left hA1 hB1
        | inr f => exact Finset.disjoint_left.mp hf_disj hs1.1 hs2.1
      | inr f =>
        cases b with
        | inl u => exact Finset.disjoint_left.mp hf_disj hs1.1 hs2.1
        | inr _ => exact hs1
    rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
    · exact h1.not_adj_right_of_left hA1 hB1
    · exact hdisj12 x y hA1 hB2
    · exact hdisj21 x y hA2 hB1
    · exact h2.not_adj_right_of_left hA2 hB2
  have hpart : (A1 ⊔ A2) ⊔ (B1 ⊔ B2) = stellationGraph G faces := by
    calc (A1 ⊔ A2) ⊔ (B1 ⊔ B2)
      _ = (A1 ⊔ B1) ⊔ (A2 ⊔ B2) := sup_sup_sup_comm A1 A2 B1 B2
      _ = stellationGraph G1 f1 ⊔ stellationGraph G2 f2 := by rw [h1.hpart, h2.hpart]
      _ = stellationGraph (G1 ⊔ G2) (f1 ∪ f2) := stellationGraph_sup G1 G2 f1 f2
      _ = stellationGraph G faces := by rw [hG, hf_union]
  have hsub1 : (stellVerts v1 f1 : Set (StellVert V)) ⊆ (stellVerts verts faces : Set (StellVert V)) := by
    rw [← hv, ← hf_union]; exact Finset.coe_subset.mpr (stellVerts_mono Finset.subset_union_left Finset.subset_union_left)
  have hsub2 : (stellVerts v2 f2 : Set (StellVert V)) ⊆ (stellVerts verts faces : Set (StellVert V)) := by
    rw [← hv, ← hf_union]; exact Finset.coe_subset.mpr (stellVerts_mono Finset.subset_union_right Finset.subset_union_right)
  have hsuppA : SupportedOn (A1 ⊔ A2) (stellVerts verts faces : Set (StellVert V)) := by
    intro x y hxy
    rcases hxy with h | h
    · exact ⟨hsub1 (h1.hsuppA h).1, hsub1 (h1.hsuppA h).2⟩
    · exact ⟨hsub2 (h2.hsuppA h).1, hsub2 (h2.hsuppA h).2⟩
  have hsuppB : SupportedOn (B1 ⊔ B2) (stellVerts verts faces : Set (StellVert V)) := by
    intro x y hxy
    rcases hxy with h | h
    · exact ⟨hsub1 (h1.hsuppB h).1, hsub1 (h1.hsuppB h).2⟩
    · exact ⟨hsub2 (h2.hsuppB h).1, hsub2 (h2.hsuppB h).2⟩
  refine ⟨hdisj, hpart, hsuppA, hsuppB, fun f hf => ?_⟩
  rw [← hf_union, Finset.mem_union] at hf
  rcases hf with hf1 | hf2
  · obtain ⟨u, v, w, htri, huv, hvw, hwu, hcase⟩ := h1.hext f hf1
    refine ⟨u, v, w, htri, huv, hvw, hwu, ?_⟩
    rcases hcase with ⟨a1, a2, b1, a3⟩ | ⟨b1, b2, a1, b3⟩
    · exact Or.inl ⟨Or.inl a1, Or.inl a2, Or.inl b1, Or.inl a3⟩
    · exact Or.inr ⟨Or.inl b1, Or.inl b2, Or.inl a1, Or.inl b3⟩
  · obtain ⟨u, v, w, htri, huv, hvw, hwu, hcase⟩ := h2.hext f hf2
    refine ⟨u, v, w, htri, huv, hvw, hwu, ?_⟩
    rcases hcase with ⟨a1, a2, b1, a3⟩ | ⟨b1, b2, a1, b3⟩
    · exact Or.inl ⟨Or.inr a1, Or.inr a2, Or.inr b1, Or.inr a3⟩
    · exact Or.inr ⟨Or.inr b1, Or.inr b2, Or.inr a1, Or.inr b3⟩

end ExtendableStellation

/-! ### Stripping f-Vertices to Recover Original-Graph Outerplanar Subgraphs -/

/-- Restrict a graph `H` on `StellVert V` back to original vertices `V` by dropping all f-vertices. -/
def stripFVerts (H : SimpleGraph (StellVert V)) : SimpleGraph V :=
  H.comap origVert

@[simp]
lemma stripFVerts_adj (H : SimpleGraph (StellVert V)) (u v : V) :
    (stripFVerts H).Adj u v ↔ H.Adj (origVert u) (origVert v) := Iff.rfl

lemma stripFVerts_disjoint {A B : SimpleGraph (StellVert V)} (h : Disjoint A B) :
    Disjoint (stripFVerts A) (stripFVerts B) := by
  rw [disjoint_iff_inf_le]
  intro u v ⟨hA, hB⟩
  exact (disjoint_iff_inf_le.mp h) ⟨hA, hB⟩

lemma stripFVerts_sup (A B : SimpleGraph (StellVert V)) :
    stripFVerts (A ⊔ B) = stripFVerts A ⊔ stripFVerts B := by
  ext u v; rfl

lemma stripFVerts_stellation (G : SimpleGraph V) (faces : Finset (Tri V)) :
    stripFVerts (stellationGraph G faces) = G := by
  ext u v; rfl

lemma IsOuterplanar.stripFVerts [Fintype V] {H : SimpleGraph (StellVert V)} (hH : IsOuterplanar H) :
    IsOuterplanar (stripFVerts H) := by
  rw [isOuterplanar_iff_emb_nat] at hH ⊢
  obtain ⟨π, hnc⟩ := hH
  refine ⟨⟨fun v => π (origVert v), fun u v huv => Sum.inl_injective (π.injective huv)⟩, ?_⟩
  intro a b c d hab hcd
  exact hnc hab hcd

end

end OuterplanarPartition
