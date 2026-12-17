# Symplectic Störmer–Verlet Duffing Oscillator, Liouville Volume & Explicit Euler Blowup Boundary Analysis

## Mathematical Formulation

For the nonlinear Duffing Hamiltonian $H(q, p) = \frac{1}{2} p^2 + \frac{1}{2} q^2 + \frac{1}{4} q^4$, the **Störmer–Verlet** kick–drift–kick integrator composes three unit-determinant shear maps, preserving the canonical symplectic 2-form $dp \wedge dq$ and Liouville phase-space volume **identically** ($\det J_{\mathrm{Verlet}} \equiv 1$ algebraically, verified to `max_liouville_err = 2.220e-16` across $20{,}000$ steps to $T = 1000$ with bounded energy oscillation `max_verlet_dh = 0.001741`).

## Failure-Wall Control (Explicit Euler Non-Symplectic Blowup)

Explicit Euler has one-step Jacobian determinant

$$
\det J_{\mathrm{Euler}}(q) = 1 + \Delta t^2\,(1 + 3 q^2) > 1 \qquad (\forall\,\Delta t \neq 0),
$$

inflating phase-space area on every step ($\det = 1.0133$ at step $0$). Energy more than doubles by step $100$ (`2.0694x`) and explodes past $10^6$ at **step `345`** — more than **$57\times$ shorter** than Störmer–Verlet's bounded $20{,}000$-step trajectory.

## Verification Summary

- **Pure-Rust Oracle (`hamilton_jacobi_symplectic_oracle.rs`):** `H0 = 1.238400`, `max_liouville_err = 2.220e-16`, `max_verlet_dh = 0.001741`; explicit Euler wall `det_step0 = 1.013300`, `euler_ratio_100 = 2.0694`, `blowup_step = 345`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
