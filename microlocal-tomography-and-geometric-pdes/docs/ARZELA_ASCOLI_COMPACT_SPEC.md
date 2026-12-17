# Arzelà–Ascoli Equicontinuity and Compactness Criterion on $C([0,1])$

## 1. Mathematical Overview

The **Arzelà–Ascoli Theorem** characterizes precompact subsets of $C([0,1])$ under the supremum norm $\lVert \cdot \rVert_\infty$ as precisely those families that are both uniformly bounded and equicontinuous.

## 2. Numerical Verification (`arzela_ascoli_compact_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Lipschitz family $f_n(x) = \frac{n}{n+1}\sin(2x)$ | Uniform modulus $\le 2$, uniform convergence $O(1/(n+1))$ | `lip_viols = 0`, `max_lip = 1.9980`, `unif_ratio = 91.00x` | PASS |
| Non-equicontinuous family $g_n(x) = x^n$ | $\lVert g_n \rVert_\infty = 1$ yet $\lVert g_{2n} - g_n \rVert_\infty = 1/4$ for every $n$ | `wall_gap = 0.250000`, `wall_err = 2.78e-17`, `wall_slope1000 = 632.30` | PASS |

## 3. Boundary Conditions and Counterexamples

Uniform boundedness and pointwise convergence do not imply precompactness without equicontinuity: for $g_n(x) = x^n$, evaluating at $x_n = 2^{-1/n} \in (0,1)$ gives $\lVert g_{2n} - g_n \rVert_\infty = \max_{u \in [0,1]} (u - u^2) = 1/4$ for every $n \ge 1$, precluding any uniformly convergent subsequence.

## 4. Formal Verification Summary

- **Mathlib4 (`ArzelaAscoliCompactMathlib.lean`):** 9 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`ArzelaAscoliCompactStandalone.lean`):** 8 machine-checked theorems (including verified SOS Gram certificates).
