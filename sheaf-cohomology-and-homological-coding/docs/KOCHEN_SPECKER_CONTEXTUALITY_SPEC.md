# Peres–Mermin Kochen–Specker Contextuality & Classical $5/6$ Parity Wall

## 1. Mathematical Overview

The **Peres–Mermin Magic Square** provides a state-independent proof of the **Kochen–Specker Theorem**: 9 two-qubit Pauli observables arranged in a $3 \times 3$ array satisfy $A^2 = I_4$, pairwise commute within every row and column, and obey operator-product constraints

$$
\prod_{c=0}^{2} A_{r, c} = +I_4 \quad (r = 0, 1, 2), \qquad \prod_{r=0}^{2} A_{r, 0} = \prod_{r=0}^{2} A_{r, 1} = +I_4, \qquad \prod_{r=0}^{2} A_{r, 2} = -I_4.
$$

Any classical non-contextual assignment $v_{r,c} \in \lbrace -1, +1 \rbrace$ hits the exact cohomological parity contradiction $+1 = \prod_r \prod_c v_{r,c} = \prod_c \prod_r v_{r,c} = -1$.

## 2. Numerical Oracle Verification (`kochen_specker_contextuality_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| 9 two-qubit Pauli involutions & 18 commutators | $A^2 = I_4$, $[A, B] = 0$ in every context | `inv_err = 0.000e0`, `comm_err = 0.000e0` | PASS |
| All 6 row/column operator products | $(+I, +I, +I)$ rows, $(+I, +I, -I)$ cols | `prod_err = 0.000e0`, `quantum_sat = 6/6` | PASS |
| Non-Contextual Hidden-Variable Wall | Exhaustive scan of all $2^9 = 512$ classical assignments | `wall_classical_sols = 0/512`, `max_sat = 5/6` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Exhaustively testing all $2^9 = 512$ non-contextual $\pm 1$ assignments confirms `0/512` solutions: classical non-contextual models can satisfy at most `5/6` (`83.33%`) of the contexts, whereas quantum mechanics satisfies `6/6` (`100%`) state-independently.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayKochenSpeckerContextualityMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayKochenSpeckerContextualityVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
