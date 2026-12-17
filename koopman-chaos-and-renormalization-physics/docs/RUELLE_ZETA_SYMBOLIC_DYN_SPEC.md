# Ruelle Dynamical Zeta Function & Pollicott Leading Pole Wall

## 1. Mathematical Overview

For a Subshift of Finite Type (SFT) with transition matrix $A$, the **Ruelle–Bowen–Lanford Dynamical Zeta Function** encodes all periodic-orbit counts $\operatorname{Fix}(f^n) = \operatorname{Tr}(A^n)$ as a rational determinant:

$$
\zeta_R(z) = \exp\left(\sum_{n=1}^{\infty} \frac{z^n}{n}\operatorname{Fix}(f^n)\right) = \frac{1}{\det(I - z A)}.
$$

On the Golden Mean SFT ($`A = \bigl[\begin{smallmatrix}1 & 1\\1 & 0\end{smallmatrix}\bigr]`$, forbidding consecutive `11`), $\operatorname{Fix}(f^n) = L_n$ (the Lucas numbers), $\zeta_R(z) = (1 - z - z^2)^{-1}$, and the leading Ruelle–Pollicott pole sits at $z_c = 1/\varphi = e^{-h_{\mathrm{top}}}$.

## 2. Numerical Oracle Verification (`ruelle_zeta_symbolic_dyn_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Brute-force periodic orbits ($n = 1..12$) | Exact match to Lucas numbers $L_n$ | `orbit_err = 0` | PASS |
| Euler product identity ($z = 0.25, 0.40$) | $\zeta_R(1/4) = 16/11$, $\zeta_R(2/5) = 25/11$ | `err_z025 = 2.220e-16`, `err_z040 = 4.441e-16` | PASS |
| Topological entropy & pole residual | $h_{\mathrm{top}} = \ln \varphi = 0.481212$, $1 - z_c - z_c^2 = 0$ | `h_top_err = 0.000e0`, `pole_res = 1.110e-16` | PASS |
| Super-Pole Failure Wall ($z = 0.65 > 1/\varphi$) | Meromorphic continuation flips negative while series diverges | `wall_mero = -13.7931`, `wall_ser60 = 4.02e5` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Beyond the convergence radius $z_c = 1/\varphi \approx 0.618034$ (at $z = 0.65$), the meromorphic rational function $(1 - z - z^2)^{-1}$ flips negative (`-13.7931`), while the strictly positive periodic-orbit exponential series explodes (`4.02e5` at $N = 60$).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayRuelleZetaSymbolicDynMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayRuelleZetaSymbolicDynVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
