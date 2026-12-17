# Poincaré–Bendixson Trapping Annulus, Stuart–Landau Limit Cycle & 3D Lorenz Chaos Wall

## 1. Overview & Mathematical Statement

In planar autonomous flows $\dot{x} = F(x)$ on $\mathbb{R}^2$, the **Poincaré–Bendixson theorem** guarantees that any nonempty compact positively invariant region free of equilibria contains a closed periodic orbit. For the canonical Stuart–Landau / Hopf normal form in polar coordinates with $\mu = 4$ and $\omega = 2\pi$:

$$
\dot{r} = r(\mu - r^2), \qquad \dot{\theta} = \omega,
$$

the compact annulus $A = \lbrace (r, \theta) : 1 \le r \le 3 \rbrace$ is strictly positively invariant:

$$
\dot{r}\rvert_{r=1} = +3 > 0, \qquad \dot{r}\rvert_{r=3} = -15 < 0,
$$

and traps the unique exponentially stable limit cycle $r^{\ast} = \sqrt{\mu} = 2$ with period $T = 1$, exact radial Lyapunov functional

$$
V(r) = \frac{1}{2}(r^2 - \mu)^2, \qquad \dot{V}(r) = -2 r^2 (r^2 - \mu)^2 \le 0,
$$

and exact Poincaré return map Floquet multiplier $P'(r^{\ast}) = e^{-2\mu T} = e^{-8} \approx 3.354626 \times 10^{-4} < 1$.

## 2. Numerical Verification (`poincare_bendixson_cycle_oracle.rs`)

- **Closed-Form vs RK4 ($\Delta t = 10^{-4}$, $T = 1.0$)**:
  - From inner boundary $r_0 = 1$: `rk4_in_err = 3.553e-15`.
  - From outer boundary $r_0 = 3$: `rk4_out_err = 0.000e0`.
- **Floquet Contraction Multiplier**: numerical central-difference $P'(2) = 0.000335460881$ vs exact $e^{-8} = 0.000335462628$ (`err = 1.747e-9`).
- **Lyapunov Contraction Ratio**: $V(r(1))/V(r(0)) = 1.797 \times 10^{-6} < 10^{-5}$.

## 3. Honest Failure Wall: 3D Lorenz Escape from Poincaré–Bendixson

In dimension $d = 3$, the Lorenz system ($\sigma = 10$, $\rho = 28$, $\beta = 8/3$) is strictly volume-contracting everywhere with constant negative divergence

$$
\nabla \cdot F = -(\sigma + 1 + \beta) = -\frac{41}{3} \approx -13.666667 < 0,
$$

and remains trapped inside a compact ellipsoid ($\max \lVert s(t) \rVert = 46.604 < 60$). Yet trajectories never converge to a fixed point or periodic limit cycle: Benettin tangent renormalization measures a strictly positive maximal Lyapunov exponent $\lambda_{\max} = 0.849003 > 0$, proving that Poincaré–Bendixson strictly fails in $\mathbb{R}^3$.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayPoincareBendixsonLimitCycleMaster.lean`)**: Exact flux signs, radial derivative `HasDerivAt`, Lyapunov nonnegativity & dissipation, and Lorenz divergence/Lyapunov wall bounds (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayPoincareBendixsonLimitCycleVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
