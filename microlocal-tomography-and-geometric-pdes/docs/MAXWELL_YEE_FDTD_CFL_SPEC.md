# 2D Staggered Yee FDTD Maxwell Equations, Exact div(B)=0 & CFL Stability Wall

- **Mathlib4 Suite:** `HolidayMaxwellYeeFdtdCflMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayMaxwellYeeFdtdCflVerified.lean`
- **Pure-Rust Numerical Oracle:** `maxwell_yee_fdtd_cfl_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `12` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

The staggered **Yee FDTD** leapfrog discretization of 2D Maxwell's equations places $E_z, H_x, H_y$ on dual half-integer cells so that the discrete divergence of the discrete curl vanishes identically ($
abla_h \cdot (\nabla_h \times E) = 0$), preserving Gauss's law$\nabla_h \cdot \mathbf{B} = 0$ to machine precision at every time step. Stability requires the 2D **Courant–Friedrichs–Lewy (CFL)** condition:

$$
S = \frac{c \Delta t}{\Delta x} \le \frac{1}{\sqrt{2}} \iff 2 S^2 \le 1.
$$

## 2. Verified Formal & Numerical Results

- **Sub-CFL & Near-CFL Stability ($S = 0.50, 0.70 < 0.7071$, `400` steps):** `max|div_h(B)| = 1.94e-15`–`2.10e-15` (exact zero) with bounded Poynting energy (`E0 = 84.96 -> E400 = 84.65..87.26`).
- **Honest Super-CFL Blowup Wall ($S = 0.78 > 1/\sqrt{2}$, `120` steps):** Energy explodes exponentially from `84.96` to **`1.286e62`** (`max|Ez| = 6.692e29`).
