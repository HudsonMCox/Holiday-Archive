# Vandermonde Determinant Product, Lagrange Partition of Unity & Coalescing/Conditioning Boundary Analysis

## Mathematical Formulation

For $n + 1$ nodes $x_0, \ldots, x_n \in \mathbb{R}$, the Vandermonde matrix $V_{i,j} = x_i^j$ has exact closed-form determinant

$$
\det V(x_0, \ldots, x_n) = \prod_{0 \le i < j \le n} (x_j - x_i),
$$

guaranteeing unique polynomial interpolation whenever all nodes are pairwise distinct. The dual **Lagrange cardinal basis** $\ell_k(x) = \prod_{j \neq k} \frac{x - x_j}{x_k - x_j}$ satisfies $\ell_k(x_m) = \delta_{km}$, the partition of unity $\sum_{k=0}^n \ell_k(x) \equiv 1$, and exact recovery of every degree-$\le n$ polynomial.

## Failure-Wall Controls

1. **Coalescing Duplicate-Node Singularity Wall:** Setting $x_1 = x_3 = 0.4$ collapses $\det V = 0.000\mathrm{e}0$ identically, destroying polynomial unisolvence.
2. **Monomial Vandermonde Conditioning Explosion Wall:** On $12$ equispaced nodes in $[0, 1]$, the monomial Vandermonde matrix explodes to $\kappa_\infty(V_{12}) = 3.174 \times 10^9 > 3 \times 10^9$, illustrating why raw monomial interpolation fails at moderate degree compared to orthogonal polynomial / barycentric bases.

## Verification Summary

- **Pure-Rust Oracle (`vandermonde_lagrange_interp_oracle.rs`):** `det_prod = 68.872594`, `det_rel_err = 3.508e-15`, `max_part_err = 1.776e-15`, `max_poly_err = 1.421e-14`; walls `det_dup = 0.000e0`, `kappa_v12 = 3.174e9`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
