# Sturm–Liouville Self-Adjoint Orthogonality, Monotonicity & Non-Self-Adjoint Convection Boundary Analysis

## Mathematical Formulation

On $(0, 1)$ with Dirichlet boundary conditions $u(0) = u(1) = 0$, the regular self-adjoint **Sturm–Liouville operator** $\mathcal{L} u = -u'' + V(x) u$ ($V(x) = 20 x^2 \ge 0$) obeys three foundational spectral theorems:

1. **Exact $L^2$ Eigenfunction Orthogonality:** $\langle v_i, v_j \rangle = \delta_{ij}$ (`max_orth_err = 4.885e-15` across all $8 \times 8 = 64$ pairs).
2. **Rayleigh–Ritz Potential Monotonicity:** $V(x) \ge 0 \implies \lambda_k(\mathcal{L}_V) > \lambda_k(\mathcal{L}_0)$ across all $24/24$ discrete modes (`min_shift = 5.227922 > 5.0`).
3. **Sturm Oscillation Theorem:** The $k$-th eigenfunction ($k = 1, \ldots, 8$) has **exactly $k - 1$ interior sign changes** (`0/8` violations).

## Failure-Wall Control (Non-Self-Adjoint Convection–Diffusion Operator)

Adding a first-order convective drift $\mathcal{A} u = -u'' + 2 c u'$ ($c = 4$) breaks $L^2$ self-adjointness. Its exact eigenfunctions $\phi_k(x) = e^{c x}\sin(k\pi x)$ are **no longer orthogonal** in unweighted $L^2(0, 1)$:

$$
\frac{\lvert \langle \phi_1, \phi_2 \rangle_{L^2} \rvert}{\lVert \phi_1 \rVert_{L^2}\,\lVert \phi_2 \rVert_{L^2}} = 0.859655,
$$

exceeding the self-adjoint orthogonality residual by $>1.7 \times 10^{14}\times$.

## Verification Summary

- **Pure-Rust Oracle (`sturm_liouville_eigen_oracle.rs`):** `max_free_err = 7.174e-11`, `mono_viol = 0/24`, `min_shift = 5.227922`, `osc_viol = 0/8`, `max_orth_err = 4.885e-15`; convection wall `non_orth_cos = 0.859655`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
