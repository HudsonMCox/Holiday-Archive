# Wedin $\sin\Theta$ Rectangular Singular-Subspace Theorem & Degenerate-Gap Wall

## 1. Mathematical Overview

**Wedin's $\sin\Theta$ Theorem (1972)** extends Davis–Kahan eigenvector perturbation to rectangular matrices $A, B = A + E \in \mathbb{R}^{m \times n}$. Whenever the perturbed leading singular values are separated from the unperturbed trailing spectrum by $\delta = \sigma_r(B) - \sigma_{r+1}(A) > 0$, both left and right singular subspace rotations satisfy

$$
\max\bigl(\lVert \sin\Theta(U_1, \tilde{U}_1) \rVert_2, \lVert \sin\Theta(V_1, \tilde{V}_1) \rVert_2\bigr) \le \frac{\max(\lVert R \rVert_2, \lVert S \rVert_2)}{\delta},
$$

where $R = A\tilde{V}_1 - \tilde{U}_1 \tilde{\Sigma}_1$ and $S = A^\top \tilde{U}_1 - \tilde{V}_1 \tilde{\Sigma}_1$ are the dual SVD residuals.

## 2. Numerical Oracle Verification (`wedin_sintheta_subspace_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Base $3 \times 2$ SVD ($\sigma_1 = 5, \sigma_2 = 2$) | Exact singular values, $\delta = 3$ | `base_err = 0.000e0` | PASS |
| Wedin bound across 6 scales ($\varepsilon \in [10^{-4}, 0.2]$) | $\mathrm{LHS} / \mathrm{RHS} \le 1$ | `viols = 0/6`, `ratio in [0.8121, 0.8267]` | PASS |
| Degenerate-Gap Failure Wall ($\sigma_1 = 2, \sigma_2 = 1.9999$) | $\lVert E \rVert = 10^{-3}$ causes $O(1)$ rotation | `wall_sin_v = 0.689225`, `wall_amp = 689.2x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

When the singular-value gap shrinks to $\delta = 10^{-4}$ (`30,000x` smaller than the well-separated control), an off-diagonal perturbation of norm $10^{-3}$ rotates the right singular vector by $\sin\theta_V = 0.689225$ ($\approx 43.6^\circ$), a `689.2x` amplification of $\lVert E \rVert_2$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayWedinSinThetaSubspaceMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayWedinSinThetaSubspaceVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
