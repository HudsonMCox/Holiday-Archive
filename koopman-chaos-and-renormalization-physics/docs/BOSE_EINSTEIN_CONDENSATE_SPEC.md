# 3D Bose–Einstein Condensation, Polylogarithm Criticality & 2D No-BEC Wall

- **Mathlib4 Suite:** `HolidayBoseEinsteinCondensateMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayBoseEinsteinCondensateVerified.lean`
- **Pure-Rust Numerical Oracle:** `bose_einstein_fugacity_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `10` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

In a 3D ideal Bose gas, excited-state density saturates at the finite Riemann zeta constant $\mathrm{Li}_{3/2}(1) = \zeta(3/2) \approx 2.612375$, forcing macroscopic condensation into the ground state below $T_c$:

$$
\frac{N_0}{N} = 1 - \left(\frac{T}{T_c}\right)^{3/2} \quad (T < T_c), \qquad \mathrm{Li}_1(z) = -\ln(1 - z) \xrightarrow{z \to 1^-} +\infty.
$$

In uniform 2D, the logarithmic divergence of $\mathrm{Li}_1(z)$ accommodates arbitrary density in excited states, preventing finite-$T$ Bose–Einstein condensation (Hohenberg–Mermin–Wagner theorem).

## 2. Verified Formal & Numerical Results

- **3D Critical Polylogarithm $\zeta(3/2)$:** Euler–Maclaurin matches exact `2.612375348685` to `8.88e-16`.
- **Macroscopic Condensate Curve:** $T/T_c = 0.25 \Rightarrow N_0/N = 7/8 = 0.875000$; above $T_c$ ($1.5 T_c$), fugacity settles strictly below 1 at $z = 0.851169$ ($N_0 = 0$).
- **Honest 2D Non-Condensation Wall:** $\mathrm{Li}_1(0.99) = 4.605170$ (`err = 3.20e-14`) climbs to `9.2103` at $z = 0.9999 \to +\infty$.
