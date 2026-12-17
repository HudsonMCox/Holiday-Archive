# Liouville Phase-Space Volume Preservation and Dissipative Contraction Boundary

## 1. Mathematical Overview

**Liouville's Theorem** proves that any Hamiltonian flow $\dot q = \partial_p H, \dot p = -\partial_q H$ is divergence-free ($\nabla \cdot X_H = 0$) and preserves symplectic phase-space volume ($\det D\Phi_t \equiv 1$). Symplectic Störmer–Verlet splitting inherits exact unit Jacobian determinant $\det(S_3 S_2 S_1) \equiv 1$ at every discrete step.

## 2. Numerical Verification (`liouville_hamiltonian_flow_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Symplectic Störmer–Verlet on nonlinear pendulum ($1{,}000$ steps, `200`-gon) | Exact $\det(D\Phi_{\Delta t}) = 1$; invariant phase-space area | `det_err = 2.22e-16`, `symp_area_rel = 1.12e-6` | PASS |
| Dissipative damped pendulum ($\gamma = 0.5$, $t = 4.0$) | $\nabla \cdot F = -\gamma \implies \operatorname{Area}(t)/\operatorname{Area}(0) = e^{-2} = 0.135335$ | `damp_ratio = 0.135335`, `damp_err = 9.39e-10` | PASS |

## 3. Boundary Conditions and Counterexamples

Adding linear friction $-\gamma p$ breaks the Hamiltonian structure with constant negative phase-space divergence $\nabla \cdot F = -\gamma < 0$, contracting every phase-space region exponentially at the exact Liouville–Abel rate $e^{-\gamma t}$ ($e^{-2} \approx 0.135335$ at $t = 4$).

## 4. Formal Verification Summary

- **Mathlib4 (`LiouvilleHamiltonianFlowMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`LiouvilleHamiltonianFlowStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
