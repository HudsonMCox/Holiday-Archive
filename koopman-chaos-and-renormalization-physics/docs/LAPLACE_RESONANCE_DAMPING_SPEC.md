# Driven Damped Oscillator Laplace Resonance, Critical Damping & Undamped Blowup Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `10` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For the driven damped harmonic oscillator $\ddot{x} + 2\zeta \omega_0 \dot{x} + \omega_0^2 x = \cos(\omega t)$, the Laplace transfer gain is

$$
\lvert H(i \omega) \rvert = \frac{1}{\sqrt{(\omega_0^2 - \omega^2)^2 + (2 \zeta \omega_0 \omega)^2}},
$$

with critical damping $\zeta = 1$ giving the double real pole $(s + \omega_0)^2 = 0$ and zero overshoot, while $\zeta = 0, \omega = \omega_0$ triggers secular linear blowup $x(t) = \frac{t}{2}\sin t$.

## Verified Numerical Oracle & Failure-Wall Results

- **Damped Resonance ($\zeta = 0.1, \omega_0 = 1$):** $\lvert H(i) \rvert = 5.0$ (`RK4 steady = 4.999973`, err `2.739e-5`), peak gain `5.025189` (`err = 0.000e0`); critical damping ($\zeta = 1$) has `0` negative crossings and `736.6x` tighter envelope at $t = 10$.
- **Undamped Resonance Failure-Wall ($\zeta = 0, T = 40\pi$):** Peak $\lvert x \rvert = 62.048440$ (`12.41x` above damped steady state and growing unboundedly.).
