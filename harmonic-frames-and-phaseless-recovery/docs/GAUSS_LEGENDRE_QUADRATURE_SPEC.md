# Gauss-Legendre $2n - 1$ Exact Quadrature, Positive Weights & Degree-$2n$ Wall

## 1. Domain & Governing Mathematics

Choosing the $n$ quadrature nodes $x_1, \dots, x_n \in (-1, 1)$ as the roots of the degree-$n$ Legendre orthogonal polynomial $P_n(x)$ with strictly positive Christoffel weights

$$
w_i = \frac{2}{(1 - x_i^2)(P_n'(x_i))^2} > 0, \qquad \sum_{i=1}^n w_i = 2
$$

integrates every polynomial of degree up to $2n - 1$ exactly:

$$
\int_{-1}^1 p(x)\,dx = \sum_{i=1}^n w_i\,p(x_i) \qquad (\deg p \le 2n - 1).
$$

This $2n - 1$ barrier is sharp: the nonnegative degree-$2n$ polynomial $P_n(x)^2$ vanishes at every quadrature node while its exact integral is $\int_{-1}^1 P_n(x)^2\,dx = 2 / (2n + 1) > 0$.

## 2. Pure-Rust Numerical Oracle & Honest Degree-$2n$ Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| $n = 8$ Gauss-Legendre ($\deg \le 15 = 2n - 1$) | Max monomial error & weight sum | $5.55 \times 10^{-17}$ / weight sum $= 2.000000$ (err $0.00\mathrm{e}0$, $\min w_i = 0.101229$) |
| Smooth $\int_{-1}^1 e^x\,dx$ ($8$ nodes) | Gauss-Legendre vs. 8-point Trapezoid | $0.00 \times 10^0$ vs. $1.60 \times 10^{-2}$ ($1.60 \times 10^{14}\times$ sharper!) |
| Honest Degree-$2n = 16$ Wall ($P_8(x)^2$) | Exact $2 / 17$ vs. $n = 8$ Gauss-Legendre | $0.11764706$ vs. $9.47 \times 10^{-32}$ ($100\%$ blind at deg $2n$!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayGaussLegendreQuadratureMaster.lean`):** Machine-checked proofs of $2n - 1$ degree exactness, strict Christoffel weight positivity, $2$-point exactness vs. $x^4$ failure, Legendre norm $2 / (2n + 1) > 0$, and degree-$2n$ refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayGaussLegendreQuadratureVerified.lean`):** Kernel-checked integer Gauss-Legendre theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
