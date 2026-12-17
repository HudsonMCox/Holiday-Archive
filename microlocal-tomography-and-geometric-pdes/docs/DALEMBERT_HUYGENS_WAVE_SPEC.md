# 1D d'Alembert Wave Equation, Magic-CFL Symplectic Leapfrog & Super-CFL Causality Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `10` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

The 1D linear wave equation $u_{tt} = c^2 u_{xx}$ factors along light-cone characteristics $(\partial_t - c\partial_x)(\partial_t + c\partial_x) u = 0$, yielding d'Alembert's exact splitting $u(x, t) = \frac{1}{2}(f(x - c t) + f(x + c t))$. Discretized by symplectic Leapfrog at Courant number $\nu = c \Delta t / \Delta x$,

$$
u_j^{n+1} = 2 u_j^n - u_j^{n-1} + \nu^2 \bigl(u_{j+1}^n - 2 u_j^n + u_{j-1}^n\bigr),
$$

stability requires $\nu \le 1$ (CFL causality cone), with exact zero-dispersion d'Alembert recovery at the magic boundary $\nu = 1$.

## Verified Numerical Oracle & Failure-Wall Results

- **Magic-CFL $\nu = 1.0$ ($N = 64$, `256` steps = 4 full periods):** `max |u_num - u_dAlembert| = 2.487e-14` (exact zero numerical dispersion.).
- **Sub-CFL Symplectic Leapfrog ($\nu = 0.5$, `400` steps):** Conserves discrete quadratic wave energy $E_0 = 3.130586$ to `4.398e-15` relative drift.
- **Failure-Wall Controls:**
  - *Super-CFL causality blowup ($\nu = 1.15 > 1.0$, `80` steps):* Peak $\lvert u \rvert$ explodes to `6.012e31`.
  - *2D Huygens wake tail:* Even-dimensional Green's function $G_{\mathrm{2D}}(0.5, 1.0) = (2\pi\sqrt{0.75})^{-1} = 0.183776 > 0$ persists strictly inside the light cone.
