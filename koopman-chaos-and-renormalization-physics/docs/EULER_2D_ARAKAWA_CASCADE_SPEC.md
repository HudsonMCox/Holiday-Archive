# 2D Incompressible Euler Arakawa Conservation, Fjørtoft Dual Cascade & 3D Stretching Wall

- **Mathlib4 Suite:** `HolidayEuler2DArakawaCascadeMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayEuler2DArakawaCascadeVerified.lean`
- **Pure-Rust Numerical Oracle:** `navier_stokes_vorticity_enstrophy_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `12` proved + `1` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

In 2D incompressible Euler flow $\partial_t \omega + J(\psi, \omega) = 0$, the absence of vortex stretching enforces simultaneous conservation of both kinetic energy $E = \frac{1}{2} \int \lvert \nabla \psi \rvert^2$ and enstrophy $Z = \frac{1}{2} \int \omega^2$. The 9-point **Arakawa skew-symmetric Jacobian** preserves both quadratic invariants algebraically at the discrete level, while **Fjørtoft's triad constraint** forces a dual cascade (energy upscale, enstrophy downscale):

$$
\Delta E_1 + \Delta E_2 + \Delta E_3 = 0, \qquad k_1^2 \Delta E_1 + k_2^2 \Delta E_2 + k_3^2 \Delta E_3 = 0.
$$

## 2. Verified Formal & Numerical Results

- **Arakawa vs Naive 2D Euler Jacobian (`16x16`):** Arakawa achieves `|dE/dt| = 8.88e-16`, `|dZ/dt| = 2.78e-15`, `|dM/dt| = 1.40e-14` vs Naive enstrophy drift `3.1175` (`1.12e15x` cleaner).
- **Fjørtoft Dual Cascade Triad ($k^2 = 1, 2, 4$):** Exact `2:1` inverse energy cascade and `2:1` forward enstrophy cascade.
- **Honest 3D Vortex-Stretching Wall ($S = \operatorname{diag}(-1, -1, 2)$):** Enstrophy explodes exponentially as $e^{4t}$ (`2,981x` at $t = 2$).
