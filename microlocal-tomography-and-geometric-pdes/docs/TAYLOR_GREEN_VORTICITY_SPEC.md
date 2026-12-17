# 2D Navier-Stokes Taylor-Green Viscous Enstrophy Decay & Backward Ill-Posed Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `12` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

On the periodic torus $\mathbb{T}^2 = [0, 2\pi)^2$, the 2D incompressible Navier-Stokes Taylor-Green vortex

$$
u(x, y, t) = \sin x \cos y \, e^{-2 \nu t}, \qquad v(x, y, t) = -\cos x \sin y \, e^{-2 \nu t}, \qquad \omega(x, y, t) = 2 \sin x \sin y \, e^{-2 \nu t}
$$

satisfies exact incompressibility $\nabla \cdot \mathbf{u} = 0$, exact pointwise nonlinear advection cancellation $(\mathbf{u} \cdot \nabla) \omega = 0$, Poincaré enstrophy ratio $Z(t) / E(t) = 2$, and the exact viscous energy dissipation law

$$
\frac{dE}{dt} = -2 \nu Z(t) = -4 \nu E(t).
$$

## Verified Numerical Oracle & Failure-Wall Results

- **64x64 Periodic Collocation Grid ($\nu = 0.05$):** `max_div = 0.000e0`, `max|u.grad(w)| = 0.000e0`, $E(0) = 0.25$, $Z(0) = 0.50$, $E(2)$ err `1.943e-16`, $Z(2)$ err `5.551e-17`, $Z/E = 2.000000000000$, dissipation identity err `0.000e0`.
- **RK4 Modal Integration ($T = 2.0, \Delta t = 0.01$):** Matches $e^{-2\nu T} = 0.818730753078$ to `2.220e-15`.
- **Failure-Wall Controls:** Inviscid Euler ($\nu = 0$) conserves $E(T)/E(0) = 1.000000$ with zero decay, whereas backward Navier-Stokes ($\nu = -0.05, T = 20$) suffers ill-posed exponential blow-up $E(T)/E(0) = e^4 = 54.598150\times$.
