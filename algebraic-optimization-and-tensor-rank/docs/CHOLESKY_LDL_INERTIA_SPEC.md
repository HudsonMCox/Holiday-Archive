# Cholesky Factorization $A = L L^T$, Triangular $\mathcal{O}(n^2)$ Solve & Indefinite $L D L^T$ Boundary Analysis

## Mathematical Formulation

A real symmetric matrix $A = A^T \in \mathbb{R}^{n \times n}$ is **symmetric positive definite** ($A \succ 0$) if and only if it admits a unique lower-triangular Cholesky factorization $A = L L^T$ with strictly positive diagonal $L_{ii} > 0$, certifying

$$
x^T A x = \lVert L^T x \rVert_2^2 \ge 0, \qquad \det(A) = \left(\prod_{i=1}^n L_{ii}\right)^2 > 0,
$$

and solving $A x = b$ via two $\mathcal{O}(n^2)$ triangular sweeps to machine precision (`recon_err = 1.776e-15`, `solve_err = 4.441e-16`, `det_rel_err = 2.142e-16`).

## Failure-Wall Control (Indefinite Negative-Pivot $L D L^T$ Wall)

On the indefinite symmetric matrix $`A_{\mathrm{indef}} = \operatorname{diag}\!\left(\begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}, 4\right)`$ (eigenvalues $\lbrace 4, 3, -1 \rbrace$), Cholesky encounters the negative pivot $d_1 = 1 - 2^2 = -3.0 < 0$ at $i = 1$ and aborts cleanly. Switching to square-root-free $L D L^T$ succeeds to `0.000e0` with $D = \operatorname{diag}(1, -3, 4)$, certifying Sylvester inertia $(2, 1, 0)$ and $\det(A_{\mathrm{indef}}) = -12$.

## Verification Summary

- **Pure-Rust Oracle (`cholesky_ldl_inertia_oracle.rs`):** `recon_err = 1.776e-15`, `solve_err = 4.441e-16`, `det_chol = 4245.375000`, `det_rel_err = 2.142e-16`; indefinite wall `fail_idx = 1`, `fail_pivot = -3.0000`, `ldlt_err = 0.000e0`, `inertia = (2, 1, 0)`, `det_indef = -12.0000`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
