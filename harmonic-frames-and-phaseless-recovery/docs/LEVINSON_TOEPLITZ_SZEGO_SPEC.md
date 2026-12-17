# Levinson-Durbin $O(N^2)$ Toeplitz Solver, Schur-Cohn Stability & Szego Factorization

## 1. Domain & Governing Mathematics

A symmetric positive-definite (SPD) Toeplitz matrix $T_N \in \mathbb{R}^{N \times N}$ with entries $(T_N)_{ij} = r_{\lvert i - j \rvert}$ is persymmetric ($J T_N J = T_N$). Exploiting this displacement structure, the Levinson-Durbin recursion updates the order-$m$ Yule-Walker predictor $a^{(m)}$ and prediction-error variance $e_m$ in $O(N^2)$ total flops via the Schur reflection coefficient $k_m$:

$$
e_{m+1} = e_m (1 - k_m^2), \qquad \det(T_N) = \prod_{m=0}^{N-1} e_m.
$$

By the Schur-Cohn stability criterion, $T_N \succ 0$ holds if and only if every reflection coefficient satisfies $\lvert k_m \rvert < 1$ (equivalently $e_m > 0$ and strictly monotone non-increasing). For the Kac-Murdock-Szego (KMS) Toeplitz matrix $r_d = \rho^d$ with $\lvert \rho \rvert < 1$, the determinant factorizes exactly as

$$
\det(T_N^{\mathrm{KMS}}) = (1 - \rho^2)^{N-1}.
$$

When a Toeplitz sequence violates positive definiteness, a reflection coefficient exceeds unity ($\lvert k_m \rvert > 1$), driving $e_{m+1} < 0$ and causing an immediate Schur-Cohn breakdown.

## 2. Pure-Rust Numerical Oracle & Honest Indefinite Toeplitz Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| SPD Toeplitz Linear System ($N = 256$) | Levinson $O(N^2)$ vs. Dense Gaussian $O(N^3)$ | $76.4\,\mu\mathrm{s}$ vs. $4091.4\,\mu\mathrm{s}$ ($53.6\times$ speedup) |
| Solver Accuracy & Schur Stability ($N = 256$) | Max error / $\max \lvert k_m \rvert$ / violations | $5.61 \times 10^{-15}$ / $0.687842 < 1$ / $0$ violations |
| Szego KMS Determinant ($N = 4, \rho = 0.6$) | $\prod e_m$ vs. $(1 - \rho^2)^3$ | $0.262144000000$ exact (err $= 0.00 \times 10^0$) |
| Honest Indefinite Toeplitz Wall ($r = [1, 0.9, -0.5, 0]$) | Schur breakdown & negative prediction variance | $\lvert k_2 \rvert = 6.8947 > 1$, $e_2 = -8.8421 < 0$ |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayLevinsonToeplitzSzegoMaster.lean`):** Machine-checked real-analysis proofs of Levinson monotone error contraction, Schur-Cohn positivity equivalence, indefinite negative-variance breakdown, KMS determinant identity, Schur complement identity, and derivative rules (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayLevinsonToeplitzSzegoVerified.lean`):** Kernel-checked scaled integer Levinson-Durbin and KMS factorization theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
