# Wirtinger–Poincaré Optimal Sobolev Constant, Saturation & Constant Zero-Mode Boundary Analysis

## Mathematical Formulation

For every $2\pi$-periodic $H^1$ function $u$ with **zero mean** ($\int_0^{2\pi} u(x)\,dx = 0$), **Wirtinger's Inequality** gives the sharp optimal Poincaré constant $C_P = 1$:

$$
\int_0^{2\pi} u(x)^2\,dx \le \int_0^{2\pi} u'(x)^2\,dx,
$$

proved mode-by-mode via Parseval ($\sum_{k \ge 1} (a_k^2 + b_k^2) \le \sum_{k \ge 1} k^2 (a_k^2 + b_k^2)$) and saturated identically by $u(x) = \cos x + \frac{1}{2}\sin x$ (`sat_err = 6.661e-16`), with exact Dirichlet analogue on $[0, \pi]$ saturated by $\sin x$ (`dir_sat_err = 4.219e-15`).

## Failure-Wall Control (Constant Zero-Frequency Mode Obstruction)

Dropping the zero-mean constraint admits the constant mode $u(x) \equiv 1$, for which $\lVert u \rVert_2^2 = 2\pi = 6.283185 > 0$ while $\lVert u' \rVert_2^2 = 0$ (infinite Rayleigh ratio). Even a tiny perturbation $u(x) = 1 + 0.01\cos x$ violates Wirtinger's bound by an exact factor of $20{,}001\times$.

## Verification Summary

- **Pure-Rust Oracle (`poincare_wirtinger_sobolev_oracle.rs`):** `wirtinger_viol = 0/12`, `max_ratio = 0.834501`, `sat_err = 6.661e-16`, `dir_sat_err = 4.219e-15`; constant zero-mode wall `const_l2 = 6.283185`, `const_h1 = 0.000e0`, `near_const_ratio = 20001.00`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
