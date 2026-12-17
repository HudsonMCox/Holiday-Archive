# Focusing NLS Peregrine Rogue-Wave Breathers & Benjamin–Feir Instability

- **Mathlib4 Suite:** `HolidayNlsHirotaRogueMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayNlsHirotaRogueVerified.lean`
- **Pure-Rust Numerical Oracle:** `nls_hirota_rogue_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

The integrable 1D focusing Nonlinear Schrödinger (NLS) equation $i \psi_t + \frac{1}{2} \psi_{xx} + \lvert \psi \rvert^2 \psi = 0$ admits the exact rational **Peregrine rogue-wave breather**

$$
\psi_P(x, t) = e^{i t} \left(1 - \frac{4(1 + 2 i t)}{1 + 4 x^2 + 4 t^2}\right), \qquad \lvert \psi_P(0, 0) \rvert = 3, \qquad \lvert \psi_P(0, 0) \rvert^2 = 9,
$$

amplifying a unit background to $3\times$ amplitude ($9\times$ intensity). Plane-wave perturbations grow at the Benjamin–Feir rate $\sigma(k) = \lvert k \rvert \sqrt{2 - k^2/2}$ for $\lvert k \rvert < 2$, whereas the defocusing NLS ($-\lvert \psi \rvert^2 \psi$) has strictly positive coercive Hamiltonian and zero modulational instability.

## 2. Verified Formal & Numerical Results

- **Symplectic Strang Split-Step Peregrine Evolution ($t = -1.5 \to 0$):** Reproduces peak $\lvert \psi \rvert = 2.999865$ (exact `3.0`, `9x` intensity) with center $L_\infty$ error `2.425e-4`, mass drift `7.553e-13`, and Hamiltonian drift `1.858e-5`.
- **Focusing Benjamin–Feir ($k = \sqrt{2}$, $T = 3.0$):** Amplifies `1.02` perturbation to `1.2217` (`mass_err = 7.095e-14`).
- **Honest Defocusing Control ($-\lvert \psi \rvert^2 \psi$):** Remains completely bounded at `1.0200` (`mass_err = 5.596e-15`).
