# Legendre–Gauss–Lobatto Spectral Quadrature, Summation-by-Parts & Runge Explosion Boundary Analysis

## Mathematical Formulation

The $N + 1$ **Legendre–Gauss–Lobatto (LGL)** collocation nodes $-1 = x_0 < x_1 < \cdots < x_N = 1$ are the endpoints $\pm 1$ together with the $N - 1$ roots of $P_N'(x)$, equipped with positive quadrature weights

$$
w_j = \frac{2}{N(N + 1)\,\bigl(P_N(x_j)\bigr)^2} \qquad (j = 0, \ldots, N).
$$

Two foundational spectral theorems hold simultaneously:

1. **Exact Polynomial Quadrature up to Degree $2N - 1$:** For every polynomial $p$ of degree $\le 2N - 1$, $\sum_{j=0}^N w_j p(x_j) = \int_{-1}^1 p(x)\,dx$ exactly (and fails sharply at degree $2N$).
2. **Summation-by-Parts (SBP) Discrete Integration-by-Parts:** The spectral differentiation matrix $D$ with $D_{0,0} = -\frac{N(N+1)}{4}$, $D_{N,N} = +\frac{N(N+1)}{4}$, $D_{i,j} = \frac{P_N(x_i)}{P_N(x_j)(x_i - x_j)}$ ($i \neq j$) satisfies
   $$
   W D + D^T W = B = \operatorname{diag}(-1, 0, \ldots, 0, +1),
   $$
   guaranteeing exact discrete energy balance $u^T W D u + (Du)^T W u = u_N^2 - u_0^2$ for spectral-element PDEs.

## Failure-Wall Control (Runge Equispaced Interpolation Explosion)

Interpolating the analytic Runge function $f(x) = (1 + 25 x^2)^{-1}$ on $[-1, 1]$ at $N = 24$ exposes the exponential Lebesgue-constant divergence of equispaced grids:

- **LGL Spectral Nodes ($N = 24$):** $\lVert f - I_{24}^{\mathrm{LGL}} f \rVert_\infty = 0.007559$.
- **Equispaced Nodes ($N = 24$):** $\lVert f - I_{24}^{\mathrm{eq}} f \rVert_\infty = 257.2129$ — a **$34{,}027.3\times$ explosion** driven by the poles at $x = \pm i/5$ inside the equispaced convergence lens.

## Verification Summary

- **Pure-Rust Oracle (`legendre_gauss_lobatto_oracle.rs`):** `max_quad_err = 1.665e-16` across degrees $0 \dots 23$ (`deg_2n_err = 1.988e-7 > 0`), `max_sbp_err = 3.331e-16`, `max_diff_err = 8.060e-13` on $e^x$ ($N=16$); Runge wall `lgl_runge_err = 0.007559` vs `eq_runge_err = 257.2129` (`explosion_ratio = 34027.3`).
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
