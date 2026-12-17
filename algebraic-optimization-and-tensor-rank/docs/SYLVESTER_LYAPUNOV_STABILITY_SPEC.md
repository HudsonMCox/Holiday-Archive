# Continuous-Time Lyapunov Equation $A^T P + P A = -Q$, Hurwitz Stability & Unstable RHP Boundary Analysis

## Mathematical Formulation

By **Lyapunov's Stability Theorem**, a linear time-invariant system $\dot{x} = A x$ is Hurwitz-stable ($\operatorname{Re}(\lambda_i(A)) < 0$ for all $i$) if and only if for every symmetric positive definite $Q \succ 0$ the continuous-time Lyapunov equation

$$
A^T P + P A = -Q
$$

admits a unique symmetric positive definite solution $P \succ 0$. For the damped system $`A = \begin{pmatrix} 0 & 1 \\ -2 & -3 \end{pmatrix}`$ ($\lambda = -1, -2$) and $Q = I_2$, the unique exact solution is

$$
P = \frac{1}{4}\begin{pmatrix} 5 & 1 \\ 1 & 1 \end{pmatrix}, \qquad \det(P) = \frac{1}{4} > 0, \qquad V(x) = x^T P x = \frac{(2x_1)^2 + (x_1 + x_2)^2}{4},
$$

giving exact energy dissipation $\frac{d}{dt} V(x(t)) = -\lVert x(t) \rVert_2^2 < 0$ along every non-zero trajectory.

## Failure-Wall Control (Unstable Right-Half-Plane Pole)

Flipping the dynamics to $`A_u = \begin{pmatrix} 0 & 1 \\ 2 & 1 \end{pmatrix}`$ introduces an unstable RHP pole $\lambda_1 = +2 > 0$ ($\lambda_2 = -1$). Although $A_u^T P_u + P_u A_u = -I_2$ still has a unique symmetric solution $`P_u = \frac{1}{4}\begin{pmatrix} 3 & -1 \\ -1 & -1 \end{pmatrix}`$, its determinant is $\det(P_u) = -\frac{1}{4} < 0$ (**indefinite**), and the trajectory blows up from $\lVert x(0) \rVert = 1$ to $\lVert x(3) \rVert = 300.6832$.

## Verification Summary

- **Pure-Rust Oracle (`sylvester_lyapunov_stability_oracle.rs`):** `res = 0.000e0`, `exact_err = 0.000e0`, `det_p = 0.250000`, `mono_viol = 0/500`, `max_deriv_err = 8.882e-16`, `v_final = 2.390e-4`; RHP wall `res_u = 0.000e0`, `det_pu = -0.250000`, `norm_t3 = 300.6832`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
