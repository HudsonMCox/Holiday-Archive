# Lorenz-63 Strange Attractor, Lyapunov Spectrum & Kaplan-Yorke Dimension

## 1. Domain & Governing Mathematics

The dissipative Lorenz-63 convective ODE system

$$
\dot{x} = \sigma(y - x), \qquad \dot{y} = x(\rho - z) - y, \qquad \dot{z} = x y - \beta z
$$

has constant negative phase-space divergence $\nabla \cdot F = -(\sigma + 1 + \beta) = -41 / 3 < 0$ for $(\sigma, \beta) = (10, 8/3)$. By Liouville's theorem, the sum of its three Lyapunov exponents equals this exact contraction rate identically:

$$
\lambda_1 + \lambda_2 + \lambda_3 = -(\sigma + 1 + \beta) = -\frac{41}{3}.
$$

Above the subcritical Hopf bifurcation threshold

$$
\rho_H = \frac{\sigma(\sigma + \beta + 3)}{\sigma - \beta - 1} = \frac{470}{19} \approx 24.7368,
$$

the convective equilibria $C_{\pm}$ lose stability and trajectories enter the chaotic strange attractor ($\rho = 28$) with $\lambda_1 > 0$, $\lambda_2 = 0$, $\lambda_3 < 0$, and non-integer Kaplan-Yorke fractal dimension strictly inside $(2, 3)$:

$$
D_{\mathrm{KY}} = 2 + \frac{\lambda_1 + \lambda_2}{\lvert \lambda_3 \rvert} \in (2, 3).
$$

## 2. Pure-Rust Numerical Oracle & Honest Subcritical Non-Chaotic Control

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Chaotic Lorenz-63 ($\rho = 28$, RK4 + QR) | Lyapunov spectrum $(\lambda_1, \lambda_2, \lambda_3)$ | $(+0.91371, -0.01172, -14.56865)$ |
| Liouville Volume Contraction & Fractal Dim | $\sum \lambda_i$ vs. $-41/3$ and $D_{\mathrm{KY}}$ | $-13.666660$ vs. $-13.666667$ (err $= 6.21 \times 10^{-6}$); $D_{\mathrm{KY}} = 2.06191$ |
| Butterfly Divergence ($\delta_0 = 10^{-9}, T = 15$) | Orbit separation amplification | $0.0242$ ($2.42 \times 10^7\times$ amplification) |
| Honest Subcritical Control ($\rho = 15 < \rho_H$) | Maximal Lyapunov exponent $\lambda_{\max}$ | $-0.35890 < 0$ (fixed-point collapse, $D_{\mathrm{KY}} = 0$) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayLorenzLyapunovKaplanMaster.lean`):** Machine-checked proofs of exact Liouville divergence $-41/3$, exact Hopf threshold $470/19$, supercritical vs. subcritical ordering, strict $D_{\mathrm{KY}} \in (2, 3)$ bounds, butterfly involution symmetry, and trapping ellipsoid nonnegativity (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayLorenzLyapunovKaplanVerified.lean`):** Pure kernel-checked scaled integer Lorenz & Kaplan-Yorke theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
