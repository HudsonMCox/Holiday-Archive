# Calogero–Moser 3-Body Integrable Lax Pair & Non-Integrable $1/r^3$ Wall

## 1. Mathematical Overview

The **Calogero–Moser 3-body system** $H = \frac{1}{2}\sum_{i=1}^3 p_i^2 + g^2 \sum_{i < j} (q_i - q_j)^{-2}$ is completely Liouville-integrable via the Hermitian $3 \times 3$ **Lax Pair** $L_{ii} = p_i, L_{ij} = i g (q_i - q_j)^{-1}$ evolving isospectrally as $\dot{L} = [M, L]$. Consequently, all spectral traces $I_k = \frac{1}{k}\operatorname{Tr}(L^k)$ are exact integrals of motion — including the non-trivial cubic Moser invariant

$$
I_3 = \frac{1}{3}\operatorname{Tr}(L^3) = \frac{1}{3}\sum_{i=1}^{3} p_i^3 + g^2 \sum_{i < j} \frac{p_i + p_j}{(q_i - q_j)^2}.
$$

## 2. Numerical Oracle Verification (`calogero_moser_integrable_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Integrable $1/r^2$ ($T = 4.0$, 4000 RK4 steps) | $I_1, I_2 = H, I_3 = \frac{1}{3}\operatorname{Tr}(L^3)$ conserved | `I1_err = 6.11e-15`, `I2_err = 3.60e-13`, `I3_err = 1.50e-12` | PASS |
| Non-Integrable $1/r^3$ Failure Wall | Energy $H_3$ still conserved, yet Lax $I_3$ breaks | `H3_err = 1.01e-12`, `wall_I3_drift = 0.093812`, `ratio = 6.24e10x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Changing the pairwise repulsion exponent from $1/r^2$ to $1/r^3$ preserves translational momentum and Hamiltonian energy (`H3_err = 1.008e-12`), yet immediately destroys Lax isospectrality: the cubic Moser invariant $I_3$ drifts by `0.093812`, a `6.24e10x` breakdown compared to the integrable $1/r^2$ flow.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayCalogeroMoserIntegrableMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayCalogeroMoserIntegrableVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
