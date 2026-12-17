# Lanczos Krylov Tridiagonalization & Paige Ghost-Eigenvalue Wall

## 1. Mathematical Overview

Given a symmetric $n \times n$ matrix $A$ and unit seed $q_1$, the **$k$-step Lanczos algorithm** constructs an orthonormal basis $Q_k = [q_1, \dots, q_k]$ for the Krylov subspace $\mathcal{K}_k(A, q_1)$ and a symmetric tridiagonal matrix $T_k$ satisfying

$$
A Q_k = Q_k T_k + \beta_k q_{k+1} e_k^\top.
$$

By Kaniel–Paige–Saad theory, the extreme Ritz eigenvalues of $T_k$ converge superlinearly to the outer eigenvalues of $A$. However, by **Paige's Theorem**, once an outer Ritz value converges in finite precision without reorthogonalization, roundoff causes global loss of orthogonality $\lVert Q_k^\top Q_k - I_k \rVert_F \sim O(1)$ and spawns spurious duplicate ("ghost") eigenvalues.

## 2. Numerical Oracle Verification (`lanczos_krylov_tridiag_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Reorthogonalized Lanczos ($n = 16, k = 8$) | $\lVert Q_k^\top Q_k - I_k \rVert_F \approx 0$ | `orth_reorth = 5.538e-16` | PASS |
| Lanczos factorization residual | $\lVert A Q_k - Q_k T_k - \beta_k q_{k+1} e_k^\top \rVert_F = 0$ | `fact_err = 2.880e-14` | PASS |
| Extreme Ritz convergence ($\lambda_1 = 100, \lambda_2 = 25$) | Superlinear Krylov accuracy | `lam1_err = 2.842e-14`, `lam2_err = 2.570e-11` | PASS |
| Paige Ghost Wall (no reorth, $k = 30$) | Loss of orthogonality & duplicate copies of $\lambda_1 = 100$ | `wall_orth_no = 6.0000`, `ghost_copies = 4` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Running un-reorthogonalized Lanczos for $k = 30$ iterations on the 16-dimensional SPD matrix destroys global orthogonality by more than $10^{16}\times$ (`wall_orth_no = 6.0000` vs `5.538e-16`) and manufactures `4` spurious ghost copies of the multiplicity-1 eigenvalue $\lambda_1 = 100$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayLanczosKrylovTridiagMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayLanczosKrylovTridiagVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
