# Prékopa–Leindler Functional Brunn–Minkowski Inequality & Bimodal Log-Concavity Wall

## 1. Domain & Frontier Problem
The Prékopa–Leindler inequality is the functional generalization of Brunn–Minkowski: whenever nonnegative integrable functions satisfy $h(\frac{x+y}{2}) \ge \sqrt{f(x)g(y)}$ everywhere,

$$
\int_{\mathbb{R}} h(z)\,dz \ge \sqrt{\left(\int_{\mathbb{R}} f(x)\,dx\right)\left(\int_{\mathbb{R}} g(y)\,dy\right)}.
$$

For Gaussians with variances $\sigma_1^2, \sigma_2^2$, infimal convolution yields exact $h(z) = e^{-z^2/(\sigma_1^2+\sigma_2^2)}$ and integral ratio $\sqrt{\frac{\sigma_1^2+\sigma_2^2}{2\sigma_1\sigma_2}} \ge 1$ by AM–GM, with exact saturation iff $\sigma_1 = \sigma_2$. Bimodal Gaussian mixtures destroy log-concavity completely.

## 2. Exact Pure-Rust Numerical Oracle (`prekopa_leindler_logconcave_oracle.rs`)
- **Gaussian Surplus ($\sigma_1 = 1, \sigma_2 = 3$):** $I_h = 5.604991 \ge \sqrt{I_f I_g} = 4.341608$, exact ratio $\sqrt{5/3} = 1.290994$ (`err = 6.661e-16`); equal-variance saturation ($\sigma = 2$) matches $\sqrt{8\pi}$ to `err = 7.105e-15`.
- **Honest Failure Wall (Bimodal Mixture $m(x) = \frac{1}{2} e^{-(x-3)^2/2} + \frac{1}{2} e^{-(x+3)^2/2}$):** Midpoint value $m(0) = 0.011109$ falls `45.01x` below $\sqrt{m(-3)m(3)} = 0.500000$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayPrekopaLeindlerLogConcaveMaster.lean`):** 16 machine-checked theorems including the exact pointwise Gaussian exponent inequality `pl_gaussian_exponent_bound` and AM–GM strict surplus (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayPrekopaLeindlerLogConcaveVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
