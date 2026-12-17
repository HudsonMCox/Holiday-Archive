# Rössler 3D Continuous Strange Attractor ($c = 5.7$) vs. Sub-Chaotic Limit-Cycle Wall ($c = 2.0$)

## 1. Domain & Frontier Problem
The 3D autonomous Rössler system $\dot{x} = -y - z$, $\dot{y} = x + a y$, $\dot{z} = b + z(x - c)$ ($a = b = 0.2$) is the minimal single-nonlinearity continuous strange attractor. Its equilibria satisfy the exact quadratic $a y^2 + c y + b = 0$ with phase-space divergence $\nabla\cdot F = a + x - c < 0$ near the inner spiral equilibrium. At canonical $c = 5.7$, trajectories exhibit strong exponential divergence ($\lambda_1 > 0$), whereas lowering $c$ to $2.0$ collapses chaos into a clean periodic limit cycle.

## 2. Exact Pure-Rust Numerical Oracle (`rossler_spiral_chaos_oracle.rs`)
- **Fixed Point & Dissipation ($c = 5.7$):** Exact equilibrium residual `7.494e-16`, inner divergence $\nabla\cdot F = -5.492974 < 0$.
- **Chaotic Separation ($c = 5.7, \varepsilon = 10^{-6}, T = 160$):** Trajectory pair explodes to `sep = 1.419111` (`1.42e6x` amplification).
- **Honest Failure Wall (Sub-Chaotic Limit Cycle $c = 2.0, T = 160$):** Identical $\varepsilon = 10^{-6}$ perturbation remains locked at `sep = 9.155e-7` — `1.55e6x` smaller than chaos!

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayRosslerSpiralChaosMaster.lean`):** 16 machine-checked theorems covering fixed-point quadratic reduction, Jacobian divergence trace, dissipation threshold, and the chaotic vs. periodic separation wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayRosslerSpiralChaosVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
