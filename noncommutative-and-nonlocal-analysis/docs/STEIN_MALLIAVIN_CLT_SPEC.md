# Stein's Method, Malliavin–Stein Fourth-Moment CLT & Heavy-Tail Non-CLT Walls

- **Mathlib4 Suite:** `HolidaySteinMalliavinCltMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidaySteinMalliavinCltVerified.lean`
- **Pure-Rust Numerical Oracle:** `stein_malliavin_clt_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `1` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

Stein's Lemma characterizes the standard Gaussian $Z \sim \mathcal{N}(0, 1)$ via the differential Stein operator $\mathbb{E}[f'(Z) - Z f(Z)] = 0$. Coupled with Malliavin calculus (Nourdin–Peccati Fourth-Moment Theorem), quantitative distance to normality for standardized Rademacher sums $S_n = n^{-1/2} \sum_{i=1}^n X_i$ is governed explicitly by the fourth-moment kurtosis defect:

$$
\mathbb{E}[S_n^4] = 3 - \frac{2}{n}, \qquad \lvert \mathbb{E}[S_n^4] - 3 \rvert = \frac{2}{n}, \qquad d_{\mathrm{KS}}(S_n, Z) = O(n^{-1/2}).
$$

## 2. Verified Formal & Numerical Results

- **Stein Operator Identity ($f(z) = z^3 + \sin z$):** $\lvert \mathbb{E}[f'(Z) - Z f(Z)] \rvert = 3.831\mathrm{e}{-15}$, $\lvert \mathbb{E}[Z^4] - 3 \rvert = 1.199\mathrm{e}{-14}$.
- **Exact Rademacher Scaling ($n = 16, 64, 256$):** KS distance decays monotonically (`0.09819 -> 0.04967 -> 0.02491`) strictly below the $1/\sqrt{n}$ Stein bound; $\lvert \mathbb{E}[S_n^4] - 3 \rvert = 2/n$ verified to `4.44e-16`.
- **Honest Heavy-Tail Cauchy Wall:** Standardized Cauchy averages remain invariant with $d_{\mathrm{KS}} = 0.12558$ for all $n$ (`5.04x` worse than $S_{256}$).
