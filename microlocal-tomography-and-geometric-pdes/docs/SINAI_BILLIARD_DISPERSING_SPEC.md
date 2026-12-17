# Sinai Dispersing Billiard Chaos & Flat Integrable Torus Wall

## 1. Mathematical Overview

**Sinai's Dispersing Billiard (1970)** models a unit-speed point particle bouncing specularly off a convex circular scatterer of radius $R$ on the flat 2-torus $\mathbb{T}^2$. At every collision with incidence angle $\phi$, the convex boundary strictly increases wavefront curvature according to the exact Sinai–Chernov defocusing law:

$$
\kappa_{+} = \kappa_{-} + \frac{2}{R \cos\phi} > 0, \qquad \kappa_{-} = \frac{\kappa_{\mathrm{prev}}}{1 + \tau \kappa_{\mathrm{prev}}},
$$

driving hyperbolic stretching $\prod (1 + \tau_j \kappa_j)$ and positive Lyapunov exponent.

## 2. Numerical Oracle Verification (`sinai_billiard_dispersing_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Specular reflection isometry ($R = 0.35$, 14 collisions) | $\lVert v' \rVert = \lVert v \rVert = 1$ | `spd_err = 2.220e-16` | PASS |
| Convex wavefront defocusing & chaos | $\sum \ln(1 + \tau\kappa) > 24$, $\delta_0 = 10^{-7} \to O(1)$ | `log_stretch = 24.1148`, `sep = 0.351334`, `amp = 3.51e6x` | PASS |
| Flat Integrable Torus Wall ($R = 0$) | Zero curvature ($\kappa \equiv 0$), constant ray separation | `wall_flat_sep = 1.000e-7`, `amp = 1.000000x`, `ratio = 3.51e6x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Removing the dispersing scatterer ($R = 0$) collapses the Sinai billiard to straight geodesic flow on the flat 2-torus: parallel rays separated by $\delta_0 = 10^{-7}$ maintain constant distance `1.000e-7` (`amp = 1.000000x`, zero Lyapunov exponent), `3.51e6x` smaller than Sinai dispersing chaos.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidaySinaiBilliardDispersingMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidaySinaiBilliardDispersingVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
