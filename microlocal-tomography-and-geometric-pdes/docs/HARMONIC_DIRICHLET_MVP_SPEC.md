# Discrete Harmonic Functions, Mean-Value Property, Dirichlet Principle & Superharmonic Wall

## 1. Domain & Governing Mathematics

A grid function $u$ satisfying the discrete 5-point Laplace equation $\Delta_h u = 0$ obeys the exact discrete Mean-Value Property at every interior vertex:

$$
u_{i,j} = \frac{1}{4}\left(u_{i-1,j} + u_{i+1,j} + u_{i,j-1} + u_{i,j+1}\right),
$$

which immediately forces both the Discrete Maximum/Minimum Principles ($\min_{\partial \Omega} u \le u \le \max_{\partial \Omega} u$) and the Dirichlet Principle: among all functions sharing boundary data $u|_{\partial \Omega}$, the harmonic solution uniquely minimizes discrete Dirichlet energy

$$
E[v] = \sum_{(p, q) \in \mathcal{E}} (v_p - v_q)^2.
$$

Conversely, introducing a positive interior source $-\Delta_h u = f > 0$ (superharmonic Poisson equation) with zero boundary data produces a strictly positive interior peak, breaking the harmonic maximum principle.

## 2. Pure-Rust Numerical Oracle & Honest Superharmonic Source Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Discrete Harmonic $u = x^2 - y^2$ ($17 \times 17$ grid) | Max error / Mean-Value res / Max-Min Principle | $6.66 \times 10^{-16}$ / $0.00 \times 10^0$ / satisfied ($[-0.875, 0.875] \subset [-1, 1]$) |
| Dirichlet Energy Principle | $E[u_{\mathrm{harm}}]$ vs. boundary-zero perturbation | $2.830566 < 3.138002$ (strict excess $+0.307436$) |
| Honest Superharmonic Wall ($-\Delta_h u = +20, u\rvert_{\partial \Omega} = 0$) | Interior peak vs. boundary max $0$ | $u_{\max} = 1.468915 > 0$ (breaks harmonic max principle!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayHarmonicDirichletMvpMaster.lean`):** Machine-checked proofs of exact 5-point stencil annihilation for $x^2 - y^2$, $x y$, and affine functions, Mean-Value maximum/minimum principles, Dirichlet energy minimization, and superharmonic-wall refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayHarmonicDirichletMvpVerified.lean`):** Kernel-checked integer discrete harmonic & Dirichlet theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
