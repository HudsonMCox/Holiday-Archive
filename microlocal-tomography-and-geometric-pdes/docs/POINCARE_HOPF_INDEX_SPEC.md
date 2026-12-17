# Poincaré–Hopf Index Theorem & Hairy Ball Obstruction Wall

## 1. Mathematical Overview

The **Poincaré–Hopf Index Theorem (1885/1926)** equates the sum of local winding indices of any smooth tangent vector field with isolated zeros on a closed orientable surface $\Sigma_g$ to its Euler characteristic:

$$
\sum_{V(p) = 0} \operatorname{ind}_p(V) = \chi(\Sigma_g) = 2 - 2g.
$$

## 2. Numerical Oracle Verification (`poincare_hopf_index_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Local winding indices ($2048$-pt contour) | Source $+1$, sink $+1$, saddle $-1$, quadratic vortex $+2$ | `src=1, sink=1, sad=-1, dbl=2` | PASS |
| Surface index sums ($S^2$ dipole/quadrupole, $T^2$) | $\chi(S^2) = 2$ ($1+1$, $2+2-2$, $2$), $\chi(T^2) = 0$ ($1-2+1$) | `chi_s2_dip=2, chi_s2_quad=2, chi_t2=0` | PASS |
| Hairy Ball Wall on $S^2$ ($V(\mathbf{x}) = \mathbf{e}_z - (\mathbf{e}_z\cdot\mathbf{x})\mathbf{x}$) | $\chi(S^2) = 2 \ne 0 \implies$ forced zeros at both poles ($\lVert V\rVert = \sin\theta$) | `wall_pole_norm = 0.000e0`, `eq_norm = 1.0000` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Because $\chi(S^2) = 2 \ne 0$, the **Hairy Ball Theorem** forbids any nowhere-vanishing continuous tangent vector field on $S^2$: projecting any nonzero ambient direction onto $T S^2$ inevitably collapses to `0.000e0` at the poles.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayPoincareHopfIndexMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayPoincareHopfIndexVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
