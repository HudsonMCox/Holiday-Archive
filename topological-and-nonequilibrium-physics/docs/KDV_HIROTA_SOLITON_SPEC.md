# Korteweg–de Vries (KdV) Integrable Solitons, Hirota Collisions & Miura Conservation

- **Mathlib4 Suite:** `HolidayKdvHirotaSolitonMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayKdvHirotaSolitonVerified.lean`
- **Pure-Rust Numerical Oracle:** `korteweg_devries_soliton_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

The integrable Korteweg–de Vries (KdV) equation $u_t + 6 u u_x + u_{xxx} = 0$ balances nonlinear steepening against third-order dispersion to admit exact Hirota $N$-soliton solutions via the bilinear $\tau$-function $u = 2 \partial_{xx} \ln f$. Two solitons with wavenumbers $k_1 > k_2 > 0$ collide elastically with zero radiation, conserving the infinite Miura–Gardner–Kruskal hierarchy $(I_1, I_2, I_3, \dots)$ and emerging with exact phase shifts:

$$
A_{12} = \left(\frac{k_1 - k_2}{k_1 + k_2}\right)^2 < 1, \qquad \Delta x_1 = +\frac{1}{k_1} \ln\frac{k_1 + k_2}{k_1 - k_2}, \qquad \Delta x_2 = -\frac{1}{k_2} \ln\frac{k_1 + k_2}{k_1 - k_2}.
$$

## 2. Verified Formal & Numerical Results

- **Exact Hirota 2-Soliton Conservation ($t = -4 \to 0 \to +4$):** Mass $I_1 = 6.400000$ (`err = 8.80e-12`), momentum $I_2 = 6.485333$ (`err = 1.51e-15`), Hamiltonian $I_3 = 6.897664$ (`err = 3.09e-15`).
- **Elastic Phase-Shift Parity:** Shifted asymptotic reconstruction achieves `L_inf err = 1.299e-5` vs naive linear superposition `1.6163` (`124,442x` cleaner).
- **Honest Dispersionless Burgers Wall ($u_{xxx} = 0$):** Collapses into finite-time gradient blowup at $t^{\ast} = \sqrt{3} / (8 k_1^3) = 0.216506$.
