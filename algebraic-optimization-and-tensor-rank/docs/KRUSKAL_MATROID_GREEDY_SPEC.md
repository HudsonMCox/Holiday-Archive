# Rado–Edmonds Matroid Greedy Theorem, Kruskal MST, and Non-Matroid Matching Boundary

## 1. Mathematical Overview

The **Rado–Edmonds Theorem** characterizes matroids as precisely those hereditary set systems $(E, \mathcal{I})$ on which the greedy algorithm produces a maximum- or minimum-weight basis for every non-negative weight function. For the graphic matroid of a connected graph $G = (V, E)$, the bases are spanning trees and the greedy algorithm specializes to **Kruskal's MST algorithm**.

## 2. Numerical Verification (`kruskal_matroid_greedy_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Kruskal MST vs exhaustive enumeration ($6$-vertex graph, `100` spanning trees) | Exact minimum weight $1 + 2 + 3 + 4 + 6 = 16$ | `mst_kruskal = 16`, `mst_brute = 16`, `trees = 100` | PASS |
| Graphic matroid basis-exchange axiom on $K_4$ ($16$ spanning trees) | Every pair $(B_1, B_2)$ and $e \in B_1 \setminus B_2$ admits $f \in B_2 \setminus B_1$ with $B_1 - e + f$ a tree | `exchange_checks = 384/384`, `viols = 0` | PASS |
| Non-matroid $P_4$ matching (weights $4, 6, 4$) | Greedy selects center edge ($6$) vs optimal endpoints ($4 + 4 = 8$, ratio $4/3$) | `greedy = 6`, `opt = 8`, `ratio = 4/3` | PASS |

## 3. Boundary Conditions and Counterexamples

When the independence system fails the matroid augmentation axiom, the greedy algorithm loses global optimality: the matching family on the 4-vertex path $P_4$ with edge weights $(4, 6, 4)$ is hereditary but not a matroid, causing greedy selection to pick the single weight-6 middle edge instead of the optimal weight-8 matching $\lbrace e_1, e_3 \rbrace$.

## 4. Formal Verification Summary

- **Mathlib4 (`KruskalMatroidGreedyMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`KruskalMatroidGreedyStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
