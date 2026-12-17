# Bernstein Trigonometric & Markov Brothers Algebraic Inequalities & Boundary $n^2$ Boundary Analysis

## 1. Mathematical Overview

**Bernstein's Inequality (1912)** bounds derivatives of degree-$n$ trigonometric polynomials linearly in $n$: $\lVert T_n' \rVert_\infty \le n \lVert T_n \rVert_\infty$. On a compact interval $[-1, 1]$, however, algebraic polynomials suffer endpoint compression and obey the **Markov Brothers Inequality (1889)**:

$$
\lVert P_n' \rVert_{[-1, 1]} \le n^2 \lVert P_n \rVert_{[-1, 1]},
$$

saturated identically by the Chebyshev polynomials $T_n(x) = \cos(n \arccos x)$ at $x = \pm 1$ where $T_n'(1) = n U_{n-1}(1) = n^2$.

## 2. Numerical Oracle Verification (`bernstein_markov_poly_ineq_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Bernstein trigonometric bound ($n = 8$, $16384$ pts) | $\lVert T_8'\rVert_\infty / (8\lVert T_8\rVert_\infty) \le 1$ | `bern_ratio = 0.535970 <= 1` | PASS |
| Markov Brothers Chebyshev saturation ($n = 4, 8, 12, 16$) | $T_n(1) = 1$, $T_n'(1) = n^2 = [16, 64, 144, 256]$ | `markov_err = 0.000e0` | PASS |
| Boundary $n^2$ Wall ($T_{16}'(1)$ vs interior $O(n)$) | $\lvert T_{15}'(0)\rvert = 15$ (interior $O(n)$) vs $\lvert T_{16}'(1)\rvert = 256 = 16 \cdot 16$ | `t15_0 = 15.0`, `t16_1 = 256.0`, `wall_amp = 16.0x` | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Applying the interior $O(n)$ Bernstein rate at the boundary of $[-1, 1]$ fails by an exact factor of $n$: for $n = 16$, $T_{16}'(1) = 256$ exceeds $n \lVert T_{16} \rVert_\infty = 16$ by `16.0x`.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`BernsteinMarkovPolyIneqMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`BernsteinMarkovPolyIneqStandalone.lean`):** 13 machine-checked theorems (including verified SOS Gram certificates).
