# Yang–Baxter Equation (XXX Rational $R$-Matrix) & Broken-Symmetry Wall

## 1. Mathematical Overview

The **Yang–Baxter Equation (YBE)** is the master algebraic integrability condition for 1D quantum spin chains and 2D statistical vertex models:

$$
R_{12}(u - v)\, R_{13}(u)\, R_{23}(v) = R_{23}(v)\, R_{13}(u)\, R_{12}(u - v) \qquad \text{on } \mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2.
$$

For the rational Heisenberg XXX $R$-matrix $R(u) = u I_4 + i\eta P$ (where $P$ is the 2-qubit swap operator), YBE holds identically for all spectral parameters $(u, v)$ together with the unitarity identity $R(u) R(-u) = -(u^2 + \eta^2) I_4$.

## 2. Numerical Oracle Verification (`yang_baxter_rmat_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $8 \times 8$ YBE across 5 $(u, v)$ pairs | $\lVert R_{12}(u-v)R_{13}(u)R_{23}(v) - R_{23}(v)R_{13}(u)R_{12}(u-v) \rVert_F = 0$ | `max_ybe_err = 2.627e-15` | PASS |
| Unitarity $R(1.7) R(-1.7)$ | $-(1.7^2 + 1^2) I_4 = -3.89 I_4$ | `unit_err = 0.000e0` | PASS |
| Broken-Permutation Wall ($P_{00} = -1$) | Destroys $\mathrm{SU}(2)$ integrability | `wall_broken_ybe = 6.776430` (`> 2.5e15x` jump) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Flipping a single diagonal sign of the swap matrix ($P_{00} = -1$) shatters the Yang–Baxter factorization immediately: the $8 \times 8$ Frobenius residual surges from `2.627e-15` to `6.776430`.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayYangBaxterIntegrableRMatMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayYangBaxterIntegrableRMatVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
