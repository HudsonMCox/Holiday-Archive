# Menger's Graph Connectivity Theorem and Edge-vs-Vertex Cut Separation Boundary

## 1. Mathematical Overview

**Menger's Theorem (1927)** states that for any two non-adjacent vertices $s, t$ in a finite undirected graph $G$, the minimum size $\kappa(s, t)$ of an $s$–$t$ vertex separator equals the maximum number of internally vertex-disjoint $s$–$t$ paths. By **Whitney's Inequality**, vertex connectivity, edge connectivity, and minimum degree satisfy $\kappa(G) \le \lambda(G) \le \delta(G)$.

## 2. Numerical Verification (`menger_vertex_connectivity_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Octahedron $K_{2,2,2}$ (`6` vertices, `12` edges) | Opposite pair $(0, 5)$ satisfies $\kappa(0, 5) = 4$ (vertex-split max-flow = exhaustive min-cut) | `oct_kappa = 4`, `oct_cut = 4` | PASS |
| Petersen graph (`10` vertices, `15` edges) | All `30` non-adjacent pairs satisfy $\kappa(s, t) = 3 = \text{min vertex cut}$ | `pet_pairs = 30`, `pet_viols = 0` | PASS |
| Bowtie graph ($K_3 \cup K_3$ sharing cut-vertex `2`) | Strict Whitney separation: $\kappa(0, 3) = 1 < \lambda(0, 3) = 2$ | `bowtie_kappa = 1`, `bowtie_lambda = 2` | PASS |

## 3. Boundary Conditions and Counterexamples

Edge-disjoint paths do not guarantee vertex-disjoint paths: in the 5-vertex bowtie graph formed by two triangles sharing a single articulation vertex, two edge-disjoint paths connect opposite vertices ($\lambda = 2$), yet removing the single shared vertex disconnects them ($\kappa = 1$).

## 4. Formal Verification Summary

- **Mathlib4 (`MengerVertexConnectivityMathlib.lean`):** 9 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`MengerVertexConnectivityStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
