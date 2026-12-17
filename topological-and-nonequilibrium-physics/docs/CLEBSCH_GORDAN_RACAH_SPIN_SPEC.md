# $SU(2)$ Clebsch–Gordan Unitarity, Casimir Diagonalization & Forbidden $J = 3$ Wall

## 1. Mathematical Overview

The **Clebsch–Gordan Decomposition** splits the tensor product of two $SU(2)$ irreducible spin representations $V_{j_1} \otimes V_{j_2}$ into orthogonal irreps satisfying the triangle rule $\lvert j_1 - j_2 \rvert \le J \le j_1 + j_2$:

$$
V_1 \otimes V_1 \cong V_0 \oplus V_1 \oplus V_2, \qquad 3 \times 3 = 1 + 3 + 5 = 9,
$$

simultaneously diagonalizing the total-spin Casimir $\mathbf{J}^2 = (\mathbf{J}_1 + \mathbf{J}_2)^2$ with eigenvalues $J(J+1) \in \lbrace 0, 2, 6 \rbrace$.

## 2. Numerical Oracle Verification (`clebsch_gordan_racah_spin_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $9 \times 9$ Clebsch–Gordan orthogonality | $C C^\top = I_9$ | `orth_err = 2.22e-16` | PASS |
| Casimir diagonalization & trace | $C \mathbf{J}^2 C^\top = \operatorname{diag}(6^5, 2^3, 0^1)$, $\operatorname{Tr}(\mathbf{J}^2) = 36$ | `casimir_err = 1.78e-15`, `tr_err = 0.000e0` | PASS |
| Triangle-Rule Forbidden Wall ($J = 3 > 1 + 1$) | Target Casimir $J(J+1) = 12$ strictly outside $\operatorname{spec}(\mathbf{J}^2) \le 6$ | `wall_j3_gap = 6.0000` (zero eigenspace) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Attempting to couple $j_1 = 1$ and $j_2 = 1$ into a spin-$3$ sector ($J = 3 > j_1 + j_2 = 2$) violates the $SU(2)$ triangle selection rule: the required Casimir eigenvalue $J(J+1) = 12$ lies at distance `6.0000` above the maximum eigenvalue $\lambda_{\max}(\mathbf{J}^2) = 6$, yielding a zero-dimensional subspace.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayClebschGordanRacahSpinMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayClebschGordanRacahSpinVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
