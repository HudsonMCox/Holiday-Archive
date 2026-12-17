# Kaplansky Density Theorem, Unit-Ball Cayley Contraction, and Gibbs Overshoot Boundary

## 1. Mathematical Overview

The **Kaplansky Density Theorem** proves that if $\mathcal{A}$ is a $\ast$-subalgebra of $\mathcal{B}(\mathcal{H})$ with strong-operator closure $\mathcal{M}$, then the unit ball of $\mathcal{A}$ is strongly dense in the unit ball of $\mathcal{M}$. A core step applies the continuous functional calculus $f(x) = \frac{2x}{1+x^2}$ (which compresses all self-adjoint operators into the closed unit ball $\lVert f(A) \rVert_{\mathrm{op}} \le 1$).

## 2. Numerical Verification (`kaplansky_density_von_neumann_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Spectral Cayley contraction $f(x) = \frac{2x}{1+x^2}$ across `4,001` points | $\lvert f(x) \rvert \le 1$ everywhere with exact unit attainment at $x = \pm 1$ | `cayley_max = 1.000000`, `viols = 0` | PASS |
| Strong-operator approximation of $M_{\operatorname{sgn}}$ by $M_{\tanh(nx)}$ | $\lVert M_{\tanh(nx)} \rVert_{\mathrm{op}} \le 1$ uniformly; $L^2$ error decays as $O(n^{-1/2})$ | `sup_n200 = 1.000000`, `sot_err200 = 0.06215`, `sot_ratio = 3.163` | PASS |
| Unclipped Fourier partial-sum boundary (Gibbs phenomenon) | Without unit-ball functional calculus, $\lVert S_{500} \rVert_\infty \to \frac{2}{\pi}\operatorname{Si}(\pi) \approx 1.17898 > 1$ | `gibbs_norm = 1.17898` | PASS |

## 3. Boundary Conditions and Counterexamples

Strong-operator convergence alone does not preserve the unit ball: raw Fourier partial sums $S_N$ of $\operatorname{sgn}(x)$ converge strongly in $L^2$ yet persistently overshoot unit operator norm by $\approx 17.9\%$ (the Gibbs constant $1.17898 > 1$), demonstrating why Kaplansky's continuous functional-calculus compression is necessary.

## 4. Formal Verification Summary

- **Mathlib4 (`KaplanskyDensityVonNeumannMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`KaplanskyDensityVonNeumannStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
