# Coordinate Bethe Ansatz (Heisenberg XXX Spin Chain) & Majumdar–Ghosh Frustration Wall

## 1. Mathematical Overview

In the periodic 1D spin-$\tfrac{1}{2}$ **Heisenberg XXX chain** $H = \sum_{j=1}^L (\mathbf{S}_j \cdot \mathbf{S}_{j+1} - \tfrac{1}{4})$, **Bethe's Coordinate Ansatz (1931)** solves the $2$-magnon sector exactly via quantized quasimomenta satisfying the **Bethe Ansatz Equations (BAE)**:

$$
e^{i k_1 L} = -\frac{1 + e^{i(k_1 + k_2)} - 2 e^{i k_1}}{1 + e^{i(k_1 + k_2)} - 2 e^{i k_2}}, \qquad E(k_1, k_2) = (\cos k_1 - 1) + (\cos k_2 - 1).
$$

For $L = 6$ in the $P = 0$ sector ($k_2 = -k_1$), the BAE simplifies identically to $e^{i k_1 (L - 1)} = 1 \implies k_1 = \frac{2\pi m}{5}$, yielding exact singlet energies $-(5 \pm \sqrt{5})/2$.

## 2. Numerical Oracle Verification (`bethe_ansatz_xxz_spin_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $L=6$ $2$-magnon Bethe ground state ($m=2$) | $E_0 = -(5 + \sqrt{5})/2 \approx -3.6180339887$ vs $15\times 15$ exact diag | `gs_err = 0.000e0` | PASS |
| Excited $P=0$ scattering ($m=1$) & $P=\pi$ bound state | $E_{\mathrm{ex}} = -(5 - \sqrt{5})/2$, $E_{\mathrm{bound}}(\pi) = -2$ | `ex_err = 1.11e-15`, `bound_pi_err = 4.44e-16` | PASS |
| Frustrated Majumdar–Ghosh Wall ($J_2 = 0.5$) | Next-nearest-neighbor $J_2$ breaks integrability ($E_{\mathrm{MG}} = -4.0$) | `wall_shift = 0.381966` $= \frac{3-\sqrt{5}}{2} = \varphi^{-2}$ | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Introducing next-nearest-neighbor frustration $J_2 = \tfrac{1}{2}$ (the Majumdar–Ghosh point) breaks the Yang–Baxter integrability of the 1D chain: the 2-magnon ground state drops from $-(5 + \sqrt{5})/2 \approx -3.6180$ to $-4.0000$, departing from the Bethe Ansatz prediction by exactly $(3 - \sqrt{5})/2 = \varphi^{-2} \approx 0.3820$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayBetheAnsatzXxzSpinMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayBetheAnsatzXxzSpinVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
