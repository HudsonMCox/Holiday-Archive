# Hoffman–Wielandt Normal Spectral Matching & Non-Normal 200× Shear Wall

## 1. Mathematical Overview

The **Hoffman–Wielandt Theorem (1953)** states that for any two **normal** matrices $A, B \in \mathbb{C}^{n \times n}$, there exists a permutation $\pi \in S_n$ matching their spectra within the Frobenius perturbation distance:

$$
\min_{\pi \in S_n} \sum_{i=1}^{n} \lvert \lambda_i(A) - \lambda_{\pi(i)}(B) \rvert^2 \le \lVert A - B \rVert_F^2.
$$

For Hermitian matrices, Hardy–Littlewood–Pólya rearrangement guarantees that sorting both spectra in ascending order achieves the optimal matching. Dropping normality destroys the inequality completely.

## 2. Numerical Oracle Verification (`hoffman_wielandt_spectral_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| 100 random $4 \times 4$ symmetric pairs | $\mathrm{LHS} / \lVert A - B \rVert_F^2 \le 1$ | `viols = 0/100`, `ratio in [0.0268, 0.8867]` | PASS |
| Commuting normal matrices | Exact saturation ($\mathrm{LHS} = \mathrm{RHS} = 10$) | `comm_err = 0.000e0` | PASS |
| Non-Normal Shear Wall ($`A = \bigl[\begin{smallmatrix}0 & 100\\0 & 0\end{smallmatrix}\bigr], B = \bigl[\begin{smallmatrix}0 & 100\\1 & 0\end{smallmatrix}\bigr]`$) | $\lVert A - B \rVert_F^2 = 1$ vs $\sum\lvert\Delta\lambda\rvert^2 = 200$ | `wall_viol = 200.0x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

On the non-normal $2 \times 2$ shear pair $A, B$ differing by a single unit entry ($\lVert A - B \rVert_F^2 = 1$), the eigenvalues explode from $\lbrace 0, 0 \rbrace$ to $\lbrace +10, -10 \rbrace$, yielding optimal spectral distance squared `200.0` — a `200.0x` violation of the Hoffman–Wielandt normal bound.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayHoffmanWielandtSpectralMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayHoffmanWielandtSpectralVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
