# Haldane Honeycomb Chern Insulator & Trivial Semenoff-Mass Wall

## 1. Mathematical Overview

The **Haldane Model (1988)** realizes a quantized anomalous Hall insulator ($\sigma_{xy} = C e^2/h$, $C = \pm 1$) on a honeycomb lattice with **zero net magnetic flux** per unit cell. Its two-band Bloch Hamiltonian $H(\mathbf{k}) = d_0(\mathbf{k}) I + \mathbf{d}(\mathbf{k}) \cdot \boldsymbol{\sigma}$ undergoes a topological phase transition at the critical Semenoff sublattice mass

$$
M_c = 3\sqrt{3}\, t_2 \lvert \sin\phi \rvert,
$$

where the Dirac gap closes at one valley ($K$) while remaining wide open ($4 M_c$) at the opposite valley ($K'$). Using the gauge-invariant **Fukui–Hatsugai–Suzuki (FHS)** plaquette product over a $36 \times 36$ Brillouin zone mesh computes the exact integer Chern number $C = \frac{1}{2\pi}\sum_{\square} \arg(U_1 U_2 U_3 U_4)$.

## 2. Numerical Oracle Verification (`haldane_chern_insulator_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Topological QAH phase ($M = 0.5 < M_c, \phi = +\pi/2$) | $C = +1$, open bulk gap | `C_pos = +1.000000000000`, `gap = 1.8558` | PASS |
| Time-reversal partner ($\phi = -\pi/2$) | $C = -1$, $C_+ + C_- = 0$ | `C_neg = -1.000000000000` | PASS |
| Critical point ($M = M_c = 0.9\sqrt{3} = 1.558846$) | Gap $= 0$ at $K$, gap $= 4 M_c$ at $K'$ | `crit_K_gap = 8.006e-16`, `kp_err = 0.000e0` | PASS |
| Trivial Semenoff-Mass Wall ($M = 2.5 > M_c$) | Discontinuous collapse to $C = 0$ | `wall_C_triv = -2.855e-17`, `gap = 1.8823` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Raising the staggered sublattice mass above $M_c$ to $M = 2.5$ re-opens a wide bulk gap (`1.8823`) while discontinuously collapsing the Chern invariant from $C = +1$ to $C = 0$ (`-2.855e-17`), eliminating the quantized Hall conductance and chiral edge states.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayHaldaneChernInsulatorMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayHaldaneChernInsulatorVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
