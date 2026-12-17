# Turing Diffusion-Driven Instability (Schnakenberg Morphogenesis) & Equal-Diffusion Boundary Analysis

## Mathematical Formulation

Alan Turing's 1952 morphogenesis mechanism proves that **diffusion — normally stabilizing — can destabilize a spatially homogeneous equilibrium** when an inhibitor diffuses much faster than an activator. For the Schnakenberg reaction–diffusion system ($a = 0.1, b = 0.9$, steady state $u^{\ast} = 1, v^{\ast} = 0.9$), the reaction Jacobian

$$
J = \begin{pmatrix} 0.8 & 1.0 \\ -1.8 & -1.0 \end{pmatrix}
$$

is strictly Hurwitz-stable without diffusion ($\operatorname{tr} J = -0.2 < 0$, $\det J = +1.0 > 0$, $\max\operatorname{Re}\lambda = -0.1$). Adding differential diffusion $D_u = 1, D_v = 30 > d_c = 8.567627$ produces the wavenumber dispersion determinant

$$
\det\bigl(J - q\operatorname{diag}(D_u, D_v)\bigr) = 30 q^2 - 23 q + 1,
$$

which achieves a strictly negative minimum $-409/120 = -3.408333 < 0$ at $q_{\ast} = 23/60$, driving a Turing spatial mode with positive exponential growth rate $\operatorname{Re}\lambda(q_{\ast}) = +0.275775 > 0$.

## Failure-Wall Control (Equal-Diffusion Stability Wall)

Setting $D_u = D_v = 1$ forces $J(q) = J - q I$, shifting all eigenvalues strictly leftward by $-q$: $\operatorname{tr} J(q) = -0.2 - 2q < 0$ and $\det J(q) = q^2 + 0.2 q + 1 > 0$ for every $q \ge 0$, locking $\max_{q \ge 0} \operatorname{Re}\lambda(q) = -0.1000 < 0$ and proving that equal diffusion can **never** generate Turing patterns.

## Verification Summary

- **Pure-Rust Oracle (`turing_gray_scott_diffusion_oracle.rs`):** `tr_j = -0.2000`, `det_j = 1.0000`, `ode_max_re = -0.1000`, `d_crit = 8.567627`, `q_star = 0.383333`, `det_q_star = -3.408333`, `turing_growth = 0.275775`; equal-diffusion wall `eq_max_re = -0.1000`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
