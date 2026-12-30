# Formal Verification of Gonçalves's Outerthickness Theorem in Lean 4

A 100% combinatorial, machine-verified Lean 4 + Mathlib proof of **Daniel Gonçalves's theorem** (STOC 2005 / JCTB preprint 2008), resolving the 1971 conjecture of Chartrand, Geller, and Hedetniemi:

> **Theorem (`OuterplanarPartition.planar_outerthickness_le_two`).**
> Every finite simple planar graph $G = (V, E)$ admits an edge bipartition $E = A \sqcup B$ such that both $G[A]$ and $G[B]$ are outerplanar.

```lean
theorem planar_outerthickness_le_two (G : SimpleGraph V) (hG : IsPlanar G) :
    ∃ A B : SimpleGraph V, Disjoint A B ∧ A ⊔ B = G ∧ IsOuterplanar A ∧ IsOuterplanar B
```

- **Companion formalization paper**: [`paper/main.tex`](paper/main.tex) and [`paper/main.pdf`](paper/main.pdf) (*A Formal Combinatorial Proof of Gonçalves's Outerthickness Theorem in Lean 4*) — `paper/main.tex` is a single self-contained LaTeX file (with inline TikZ diagrams and embedded bibliography) ready for direct arXiv upload.
- **Streamlined human-readable proof**: [`paper/human_proof.tex`](paper/human_proof.tex) and [`paper/human_proof.pdf`](paper/human_proof.pdf) (*Every Planar Graph Splits into Two Outerplanar Graphs: A Streamlined, Self-Contained Proof*) — a standalone, color-illustrated mathematical exposition that omits the unnecessary $4$-connected Hamiltonian / $S$-free machinery, develops a five-rule algebraic COG gluing calculus upfront, and maps one-to-one to the Lean 4 theorems.
- **Executable Python reference & interactive visualizer**: [ghergalla/outerplanar_partitioning](https://github.com/ghergalla/outerplanar_partitioning)

---

## Certification Summary

- **Implementation**: Google Antigravity with Gemini Neon on High (High thinking level), machine-checked by the Lean 4 kernel
- **Toolchain**: Lean `v4.37.1` with Mathlib (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Size**: 20 Lean files (27,676 lines), 147 definitions/structures, 506 theorems/lemmas
- **Zero gaps**: 0 `sorry`, 0 `admit`, 0 custom `axiom`s, 0 code warnings
- **Axiom check** (`lake env lean scripts/check_axioms.lean`):
  ```text
  'OuterplanarPartition.planar_outerthickness_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OuterplanarPartition.planarTriangulation_outerthickness_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OuterplanarPartition.property_17' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OuterplanarPartition.property_13' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OuterplanarPartition.property_14' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Standalone external audit** (`lake env lean scripts/audit_check.lean`):
  - Restates the theorem directly in terms of `edgeSet` disjoint union and pointwise adjacency (`edge_partition_restated`, `edge_partition_pointwise`) and checks `Crosses` against an independent arc specification (`crosses_spec`, `crosses_shared_endpoint`).
  - Proves concrete non-vacuity and obstruction checks: $K_4$ is planar (`K4_isPlanar`), not outerplanar (`K4_not_isOuterplanar`), and requires both parts to be nonempty (`K4_both_parts_nonempty`); both Kuratowski obstructions $K_5$ (`K5_not_isPlanar`) and $K_{3,3}$ (`K33_not_isPlanar`) are rejected by `IsPlanar`; `IsPlanar` is invariant under vertex embeddings / isolated vertices (`isPlanar_map_iff`), implied by `IsOuterplanar` (`isPlanar_of_isOuterplanar`), and holds on `Fin 0`, `Fin 1`, `Fin 2`, `⊥`, and disconnected mixed graphs (`mixed_isPlanar`).
  - Sweeps every constant across all 19 imported `OuterplanarPartition` modules (5,631 kernel constants): 0 custom axioms / `opaque` / `partial` / `implemented_by` / `extern` declarations (only Lean's 4 auto-generated well-founded codegen `._unsafe_rec` stubs), and the union of axioms across every library constant is strictly `[Quot.sound, Classical.choice, propext]`.

---

## Trusted Base (Combinatorial Definitions)

The entire formalization avoids continuous $\mathbb{R}^2$ topology and the continuous Jordan Curve Theorem by working purely with finite combinatorial structures:

1. **Planarity (`IsPlanar G`)** ([`OuterplanarPartition/GraphMap.lean`](OuterplanarPartition/GraphMap.lean)):
   `G` admits a `GenusZeroMap G` — a finite combinatorial map on directed edges (darts) with fixed-point-free edge reversal $\alpha$, vertex-transitive rotation $\sigma$, face permutation $\varphi = \sigma^{-1} \circ \alpha$, and genus-0 Euler characteristic $|V_{\text{active}}| - |E| + |F| = 2C$.
2. **Outerplanarity (`IsOuterplanar G`)** ([`OuterplanarPartition/Outerplanar.lean`](OuterplanarPartition/Outerplanar.lean)):
   There exists a cyclic vertex ordering $\pi : V \simeq \operatorname{Fin} |V|$ such that no two edges of $G$ cross as chords of the cycle.

---

## Quick Start & Reproducing Verification

Requires [`elan`](https://github.com/leanprover/elan).

```bash
# 1. Fetch prebuilt Mathlib oleans (recommended) and build the full proof
lake exe cache get
lake build

# 2. Verify only standard Lean axioms are used
lake env lean scripts/check_axioms.lean

# 3. Run the standalone specification, K4/K5/K3,3, and environment-wide audit
lake env lean scripts/audit_check.lean
```

---

## Module Architecture

| Module | Lines | Defs / Structs | Thms / Lemmas | Role |
|---|---:|---:|---:|---|
| [`Outerplanar.lean`](OuterplanarPartition/Outerplanar.lean) | 2,158 | 12 | 64 | `IsOuterplanar`, `IsCOG`, `IsCOGBridge`, `IsSide`, 1-sum, 2-sum along a side, bridge-path gluing, vertex/bridge deletion |
| [`OuterplanarGluing.lean`](OuterplanarPartition/OuterplanarGluing.lean) | 779 | 1 | 28 | Side/bridge preservation, `HasTwoCompsSep` propagation, triangle and fan attachment helpers |
| [`DartMap.lean`](OuterplanarPartition/DartMap.lean) | 1,564 | 9 | 63 | Finite combinatorial maps `(α, σ, φ)`, Euler's inequality `χ ≤ 2C`, discrete bridge-face duality |
| [`DartMapOps.lean`](OuterplanarPartition/DartMapOps.lean) | 1,774 | 15 | 73 | Edge insertion/deletion, vertex splitting, and genus-0 preservation |
| [`GraphMap.lean`](OuterplanarPartition/GraphMap.lean) | 3,202 | 16 | 27 | `GenusZeroMap`, `IsPlanar`, graph-level triangulation augmentation |
| [`CycleUnzip.lean`](OuterplanarPartition/CycleUnzip.lean) | 1,513 | 20 | 41 | Combinatorial cycle unzipping (discrete Jordan separation along simple cycles) |
| [`PlanarTriangulation.lean`](OuterplanarPartition/PlanarTriangulation.lean) | 1,405 | 16 | 37 | `PlanarTriangulation`, `reorientOuter`, `splitSeparatingTriangle`, `triangulatePlanarMap` |
| [`WTriangulation.lean`](OuterplanarPartition/WTriangulation.lean) | 1,853 | 16 | 25 | `WTriangulation`, `toWTriangulation`, `mirror`, `extractInsideCycle`, `splitAlongChord` |
| [`WTriangulationOps.lean`](OuterplanarPartition/WTriangulationOps.lean) | 1,617 | 9 | 15 | Fan peeling, boundary rotations, neighbor sweeps |
| [`CombinatorialMap.lean`](OuterplanarPartition/CombinatorialMap.lean) | 1,278 | 9 | 26 | `adjacentPath` (BFS in $W[V_a]$) and discrete Case 2.2 separation (`case22_find_best_zw`) |
| [`Stellation.lean`](OuterplanarPartition/Stellation.lean) | 352 | 8 | 28 | Stellation `V ⊕ Tri V`, `ExtendableStellation`, `stripFVerts` |
| [`Prop13_14Defs.lean`](OuterplanarPartition/Prop13_14Defs.lean) | 1,513 | 15 | 19 | `IsThreeBoundary`, `Property13Inv`, `Prop14Preconds`, `Property14Inv`, fan/bridge gluing combinators |
| [`Prop13Cases.lean`](OuterplanarPartition/Prop13Cases.lean) | 1,261 | 0 | 10 | Property 13: `Base_K3`, `Case_1.1`, `Case_1.2`, `Case_1.3` |
| [`Prop13Case14.lean`](OuterplanarPartition/Prop13Case14.lean) | 1,649 | 0 | 8 | Property 13: `Case_1.4.1`, `Case_1.4.2` |
| [`Prop14Case21.lean`](OuterplanarPartition/Prop14Case21.lean) | 2,034 | 0 | 9 | Property 14: `Case_2.1`, `Case_2.2.1`, `Case_2.2.2` |
| [`Prop14Case22.lean`](OuterplanarPartition/Prop14Case22.lean) | 2,402 | 0 | 12 | Property 14: `Case_2.2.3` (Fig. 32), `Case_2.2.4` (double fan peel) |
| [`Properties13_14.lean`](OuterplanarPartition/Properties13_14.lean) | 202 | 0 | 3 | Mutual strong induction dispatching all 11 cases (`property_13`, `property_14`) |
| [`Property17.lean`](OuterplanarPartition/Property17.lean) | 1,059 | 1 | 16 | Separating 3-cycle decomposition and f-vertex replacement (`property_17`) |
| [`Main.lean`](OuterplanarPartition/Main.lean) | 55 | 0 | 2 | `planarTriangulation_outerthickness_le_two`, `planar_outerthickness_le_two` |
| [`OuterplanarPartition.lean`](OuterplanarPartition.lean) | 6 | 0 | 0 | Root library import |
| **Total** | **27,676** | **147** | **506** | |

---

## Errata Resolved from Gonçalves's 2008 Preprint

During formalization (and earlier in the Python reference implementation), three minor prose typos in Gonçalves's 2008 extended preprint were formally resolved against the paper's figures:

1. **Case 2.2 (pp. 11 & 30)**: The prose writes $d_z = d_x$ or $d_z = d_{x+1}$, whereas the preceding index ordering and Cases 2.2.2 / 2.2.4 require the predecessor $d_{x-1}$ (decreasing toward $d_1$).
2. **Case 2.2.3 (p. 33, Fig. 32)**: The prose puts $e_i e'_i \in G_A$ for $1 \le i \le t$, colliding with $e_t e'_t \in G_B$; Figure 32 correctly has $e_i e'_i \in G_A$ for $1 \le i < t$, and for the terminal face $(d_x, e_t, a_y)$ places the support edge at $d_x a_y$ ($d_x e'_t, a_y e'_t \in G_A$ and $e_t e'_t, e_t a_y \in G_B$).
3. **Property 17 (p. 40, Fig. 35)**: When replacing the f-vertex of a separating 3-cycle $(a', b', c')$ (support edge $a'b'$), the prose writes $A'_i = A_i \setminus \{a'b', b'c'\}$; the correct deletion is $\{a'c', b'c'\}$ (i.e., deleting bridge $b'c'$ from $A_i$ and bridge $c'a'$ from $B_i$, preserving $a'b'$ so it agrees with the exterior partition).

---

## License

MIT License — see [`LICENSE`](LICENSE).
