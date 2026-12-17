# Cayley's Tree Formula, Prüfer Bijection, Kirchhoff Determinant & Disconnected Boundary Analysis

## 1. Mathematical Overview

**Cayley's Formula (1889)** counts labeled spanning trees of $K_n$ as $n^{n-2}$, proved bijectively by **Prüfer (1918)** via length-$(n-2)$ vertex codes ($\deg(v) = 1 + \mathrm{count}(v)$) and algebraically by **Kirchhoff's Matrix-Tree Theorem (1847)**: for any graph $G$, the number of spanning trees equals every $(n-1)\times(n-1)$ cofactor $\det(L(G)_{i,i})$ of its graph Laplacian.

## 2. Numerical Oracle Verification (`prufer_cayley_trees_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Exhaustive Prüfer bijection ($n = 5$, all $5^3 = 125$ codes) | $100\%$ round-trip invertibility & degree-frequency identity | `total = 125`, `rt_viols = 0`, `deg_viols = 0` | PASS |
| Kirchhoff Matrix-Tree cofactor ($K_3..K_7$) | $\det(L(K_n)_{1,1}) = [3, 16, 125, 1296, 16807]$ | `kirch_err = 1.09e-11`, `k6_trees = 1296` | PASS |
| Disconnected $K_3 \sqcup K_3$ Wall ($n = 6$) | Zero bridges $\implies \operatorname{rank}(L) = 4 < 5 \implies \det = 0$ | `wall_disc_trees = 0.000e0` (vs `1296`) | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Removing all cross-edges between two $K_3$ components on $6$ vertices drops the Laplacian rank from $5$ to $4$ and collapses the Kirchhoff cofactor determinant from `1,296` identically to `0.000e0` spanning trees.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`PruferCayleyTreesMathlib.lean`):** 8 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`PruferCayleyTreesStandalone.lean`):** 11 machine-checked theorems (including verified SOS Gram certificates).
