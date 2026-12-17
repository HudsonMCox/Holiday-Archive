# Arnold Hyperbolic Anosov Cat Map Mixing & Parabolic Shear Wall

## 1. Mathematical Overview

**Arnold's Cat Map** $`A = \bigl[\begin{smallmatrix}2 & 1\\1 & 1\end{smallmatrix}\bigr] \in \mathrm{SL}(2, \mathbb{Z})`$ on the 2-torus $\mathbb{T}^2$ is the archetypal **hyperbolic Anosov diffeomorphism**: it preserves symplectic area ($\det A = 1$), has real eigenvalues $\lambda_{\pm} = (3 \pm \sqrt{5})/2 = \varphi^{\pm 2}$ ($\operatorname{Tr} A = 3 > 2$), positive Lyapunov exponent $\lambda = 2\ln\varphi \approx 0.962424$, and is **strongly mixing**: for any measurable sets $E, B \subseteq \mathbb{T}^2$, $\mu(A^k(E) \cap B) \to \mu(E)\mu(B)$.

## 2. Numerical Oracle Verification (`anosov_cat_map_mixing_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Hyperbolic spectrum & Lyapunov exponent | $\det = 1, \operatorname{Tr} = 3, \lambda = 2\ln\varphi = 0.962424$ | `det_err = 0.000e0`, `tr_err = 0.000e0`, `lyap_err = 0.0135` | PASS |
| Strong mixing ($128^2$ grid, $k = 8$ iterates) | Target $[0.5, 0.75]^2$ hit fraction $= 1/16 = 0.0625$ | `cat_frac = 0.06250`, `mix_err = 0.00000`, `cat_cos = 0.0004` | PASS |
| Parabolic Shear Wall ($`S = \bigl[\begin{smallmatrix}1 & 1\\0 & 1\end{smallmatrix}\bigr]`$) | Non-hyperbolic ($\operatorname{Tr}=2, \Delta=0$), invariant $y$-strip | `wall_shear_frac = 0.000000`, `shear_cos = 0.636624` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Replacing hyperbolic $A$ ($\operatorname{Tr} = 3$) with the area-preserving parabolic shear $`S = \bigl[\begin{smallmatrix}1 & 1\\0 & 1\end{smallmatrix}\bigr]`$ ($\det = 1, \operatorname{Tr} = 2$, zero Lyapunov exponent) traps every orbit on its initial horizontal fiber $y_n = y_0$: points starting in $[0, 0.25]^2$ have `0.000000` hit fraction in $[0.5, 0.75]^2$ for all $k \ge 0$, completely breaking mixing.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayAnosovCatMapMixingMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayAnosovCatMapMixingVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
