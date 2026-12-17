# Hausdorff–Young Inequality, Babenko–Beckner Sharp Constant & $p > 2$ Boundary Analysis

## 1. Mathematical Overview

For $1 \le p \le 2$ and Hölder conjugate $\frac{1}{p} + \frac{1}{q} = 1$, the **Babenko–Beckner Sharp Hausdorff–Young Inequality (1975)** refines $\lVert \hat{f} \rVert_q \le \lVert f \rVert_p$ to the optimal constant saturated exclusively by Gaussians:

$$
\lVert \hat{f} \rVert_q \le A_p \lVert f \rVert_p, \qquad A_p = \left(\frac{p^{1/p}}{q^{1/q}}\right)^{1/2} < 1 \quad (1 < p < 2).
$$

## 2. Numerical Oracle Verification (`hausdorff_young_fourier_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Gaussian saturation ($p = \frac{4}{3}, q = 4$) | $\lVert \hat{g}\rVert_4 / \lVert g\rVert_{4/3} = A_{4/3} = 0.9366870744$ | `beckner_err = 3.33e-16` | PASS |
| Non-Gaussian boxcar $\mathbf{1}_{[-1/2, 1/2]}$ | $\lVert \operatorname{sinc}\rVert_4 = (2/3)^{1/4} = 0.9036 < A_{4/3}$ | `gap = 0.033085 > 0` | PASS |
| Super-Quadratic $p = 4 > 2$ Wall ($N = 256$ Rademacher DFT) | $\lVert \hat{f}\rVert_{4/3} / \lVert f\rVert_4$ diverges as $N^{1/4}$ | `wall_p4_ratio = 3.3951` (`3.62x` above $A_{4/3}$) | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Crossing above $p = 2$ ($p = 4, q = \frac{4}{3}$) breaks Fourier $L^p \to L^q$ boundedness completely: Rademacher-sign DFT spectra cancel to $O(N^{1/2})$ in space via Khintchine while staying flat in frequency, driving $\lVert \hat{f} \rVert_{4/3} / \lVert f \rVert_4$ to `3.3951` at $N = 256$ and diverging as $N^{1/4}$.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`HausdorffYoungFourierMathlib.lean`):** 8 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HausdorffYoungFourierStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
