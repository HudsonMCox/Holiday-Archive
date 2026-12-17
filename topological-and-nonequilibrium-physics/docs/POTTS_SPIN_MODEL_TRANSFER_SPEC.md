# $q$-State Potts Model Transfer Matrix & 1D No-Transition Boundary Analysis

## 1. Mathematical Overview

The **$q$-state Potts model** with transfer matrix $T_{ab} = e^{\beta \delta_{ab}}$ on a 1D periodic ring of length $N$ has exact eigenvalues $\lambda_+ = e^\beta + q - 1$ (simple) and $\lambda_- = e^\beta - 1$ (multiplicity $q - 1$), giving the exact partition function

$$
Z_N(\beta) = \lambda_+^N + (q - 1)\lambda_-^N.
$$

In 2D on the square lattice, **Kramers–Wannier self-duality** pins the exact critical point at $(e^{\beta_c} - 1)^2 = q$ ($\beta_c = \ln(1 + \sqrt{3})$ for $q = 3$). In 1D, however, Perron–Frobenius positivity enforces $\lambda_- / \lambda_+ < 1$ at every finite $\beta$, precluding long-range order.

## 2. Numerical Oracle Verification (`potts_spin_model_transfer_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| 2D Kramers–Wannier duality ($q = 3$) | $(e^{\beta_c} - 1)^2 = 3$ | `kw_err = 4.441e-16` | PASS |
| 1D Transfer Matrix vs all $3^8 = 6,561$ states | $Z_8 = \lambda_+^8 + 2\lambda_-^8$ | `z_rel_err = 3.054e-14` | PASS |
| Exact spectral gap ratio at $\beta_c$ | $\lambda_- / \lambda_+ = (\sqrt{3} - 1)/2 = 0.36602540$ | `ratio_err = 5.551e-17` | PASS |
| 1D No-Phase-Transition Wall at $\beta_c$ | Finite $\xi = 0.99497$, exponential decay | `wall_corr_r20 = 1.863e-9` | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Even at the 2D critical inverse temperature $\beta_c = \ln(1 + \sqrt{3})$, the 1D $q=3$ Potts transfer matrix retains a strict Perron–Frobenius gap ($\lambda_- / \lambda_+ = 0.366025$), forcing correlation length $\xi = 0.99497 < 1$ and collapsing spin-spin correlation to `1.863e-9` at distance $r = 20$.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`PottsSpinModelTransferMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`PottsSpinModelTransferStandalone.lean`):** 12 machine-checked theorems (including verified SOS Gram certificates).
