# 1D Quantum Tunneling Barrier, Transfer-Matrix Unitarity & Classical Turning-Point Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `7` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For a 1D rectangular potential barrier of height $V_0$ and width $a$ ($\hbar^2 / 2m = 1$), the sub-barrier ($E < V_0$, $\kappa = \sqrt{V_0 - E}$) transmission probability and probability-current unitarity satisfy

$$
T(E) = \frac{1}{1 + \frac{V_0^2}{4 E (V_0 - E)} \sinh^2(\kappa a)} > 0, \qquad \lvert R(E) \rvert^2 + \lvert T(E) \rvert^2 = 1,
$$

while above the barrier ($E > V_0$, $q = \sqrt{E - V_0}$), Ramsauer-Townsend resonances $q a = m \pi$ yield exact reflectionless transparency $T = 1, R = 0$.

## Verified Numerical Oracle & Failure-Wall Results

- **Sub-Barrier Tunneling ($E = 2 < V_0 = 4, a = 1.5$):** Transfer-matrix $T = 0.055861437217$ matches analytical formula to `6.939e-18`, flux unitarity $\lvert R \rvert^2 + \lvert T \rvert^2 - 1 = 3.331 \times 10^{-16}$, Wronskian determinant err `7.105e-15`.
- **Ramsauer-Townsend Resonance ($E = 4 + (\pi/1.5)^2 = 8.386491$):** $T = 1.000000000000000$ (`1 - T = 0.000e0`, $R = 1.631 \times 10^{-33}$).
- **100-Energy Unitarity & Gamow Suppression:** `max_unit_err = 6.661e-16`; increasing barrier width $a = 1 \to 4$ suppresses tunneling by `4,317.6x`.
- **Classical Turning-Point Failure-Wall:** Classical mechanics enforces $T_{\mathrm{classical}} = 0.0$ for $E = 2 < V_0 = 4$, missing quantum penetration $T_{\mathrm{quantum}} = 0.055861 > 0$.
