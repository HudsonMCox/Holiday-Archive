# van der Pol Self-Sustained Limit Cycle, Liénard Energy Balance & Stiff Relaxation Wall

## 1. Overview & Mathematical Statement

The **van der Pol oscillator**

$$
\ddot{x} - \mu(1 - x^2)\dot{x} + x = 0, \qquad \mu > 0,
$$

obeys the exact instantaneous mechanical energy balance

$$
\frac{d}{dt}\left(\frac{1}{2}\dot{x}^2 + \frac{1}{2}x^2\right) = \mu(1 - x^2)\dot{x}^2,
$$

which strictly pumps energy for $\lvert x \rvert < 1$ and strictly dissipates energy for $\lvert x \rvert > 1$. On the unique stable limit cycle, total work over one period vanishes identically:

$$
\oint \mu(1 - x^2)\dot{x}^2\,dt = 0.
$$

In the weakly nonlinear Krylov–Bogoliubov regime ($\mu \ll 1$), the cycle amplitude and period satisfy $A(\mu) = 2 + O(\mu^2)$ and $T(\mu) = 2\pi(1 + \mu^2 / 16) + O(\mu^4)$.

## 2. Numerical Verification (`van_der_pol_relaxation_oracle.rs`)

- **Weak Regime ($\mu = 0.05$)**: $A = 2.000026022$ (`err_from_2 = 2.602e-5`), $T = 6.284166994$ vs Krylov–Bogoliubov $6.284167055$ (`err = 6.075e-8`), net cycle work `2.584e-7`.
- **Strong Regime ($\mu = 2.0$)**: $A = 2.019891384$, $T = 7.629874501$, net cycle work `2.963e-7`.

## 3. Honest Failure Wall: Stiff Relaxation Time-Step Blowup at $\mu = 20$

At $\mu = 20$, the Jacobian eigenvalue on the slow manifold ($\lvert x \rvert = 2$) reaches $\lambda \approx -\mu(x^2 - 1) = -60$. Explicit fixed-step RK4 with $\Delta t = 0.1$ yields $\Delta t \lvert \lambda \rvert = 6.0 > 2.785$ (the classical RK4 real-axis stability limit) and blows up (`coarse_rk4 blew_up = true`), whereas fine RK4 ($\Delta t = 10^{-3}$) smoothly resolves the relaxation oscillation (`max |x| = 2.007790`).

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayVanDerPolRelaxationOscillatorMaster.lean`)**: Exact energy nonnegativity, inner pumping & outer dissipation sign theorems, cubic nullcline `HasDerivAt`, and stiff RK4 CFL violation wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayVanDerPolRelaxationOscillatorVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
