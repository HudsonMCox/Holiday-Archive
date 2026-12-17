# Chebyshev Spectral Approximation, Minimax Equioscillation & Runge Phenomenon

- **Mathlib4 Suite:** `HolidayChebyshevSpectralRungeMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayChebyshevSpectralRungeVerified.lean`
- **Pure-Rust Numerical Oracle:** `chebyshev_spectral_gibbs_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

High-degree polynomial interpolation of analytic functions on equispaced nodes suffers exponential **Runge divergence** ($\Lambda_N \sim 2^N / (e N \log N)$), whereas Chebyshev–Lobatto nodes $x_k = \cos(\pi k / N)$ keep the Lebesgue constant logarithmic ($\Lambda_N \le 1 + \frac{2}{\pi} \log(N + 1)$) and yield geometric spectral convergence. Monic Chebyshev polynomials $2^{1-n} T_n(x)$ uniquely minimize the $L_\infty[-1, 1]$ norm among all monic degree-$n$ polynomials:

$$
T_{n+1}(x) = 2 x T_n(x) - T_{n-1}(x), \qquad T_n(x)^2 + (1 - x^2) U_{n-1}(x)^2 = 1, \qquad \lVert 2^{1-n} T_n \rVert_{\infty} = 2^{1-n}.
$$

## 2. Verified Formal & Numerical Results

- **Runge Function $1/(1 + 25 x^2)$ Interpolation:** At $N = 16$, Chebyshev beats equispaced by `392.1x`; at $N = 24$, equispaced explodes to `2.5721e2` (`Leb = 1.38e5`) while Chebyshev drops to `8.1657e-3` (`Leb = 2.9844`, **`31,499.0x` sharper**).
- **Minimax Degree-8 Equioscillation:** $\max \lvert T_8 / 128 \rvert = 0.0078125$ (`err = 0.00e0`, `128x` smaller than monic $x^8$).
- **Honest Non-Analytic Kink Wall ($f(x) = \lvert x \rvert$):** Convergence slows cleanly to algebraic $O(1/N)$ (`0.03719 -> 0.01864`, ratio `2.00x`).
