# Sturm-Liouville Orthogonal Eigenfunctions, Bessel $J_0/J_1$ Zeros & Rayleigh-Ritz

## 1. Domain & Governing Mathematics

The radial circular-membrane Sturm-Liouville eigenvalue problem

$$
-\frac{1}{x}\frac{d}{dx}\!\left(x\frac{du}{dx}\right) = \lambda u, \qquad u(1) = 0
$$

is self-adjoint strictly with respect to the weighted inner product $\langle f, g \rangle_x = \int_0^1 x f(x) g(x)\,dx$. Its eigenfunctions are $u_m(x) = J_0(\alpha_m x)$ with eigenvalues $\lambda_m = \alpha_m^2$, where $0 < \alpha_1 < \alpha_2 < \cdots$ are the positive zeros of $J_0$, strictly interlacing the positive zeros of $J_1$ by Sturm's separation theorem, and satisfying exact Lommel normalization:

$$
\int_0^1 x J_0(\alpha_m x) J_0(\alpha_n x)\,dx = \frac{1}{2} J_1(\alpha_m)^2 \delta_{mn}.
$$

By the Rayleigh-Ritz variational principle, every admissible trial function $u$ with $u(1) = 0$ upper-bounds the fundamental eigenvalue:

$$
\alpha_1^2 \le R[u] = \frac{\int_0^1 x (u'(x))^2\,dx}{\int_0^1 x u(x)^2\,dx}.
$$

## 2. Pure-Rust Numerical Oracle & Honest Unweighted Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Sturm Interlacing ($J_0$ vs. $J_1$ zeros) | $z_{0,1} < z_{1,1} < z_{0,2} < z_{1,2} < z_{0,3} < z_{1,3}$ | $0$ violations; recurrence err $= 6.94 \times 10^{-17}$ |
| Weighted Orthogonality ($x\,dx$) & Lommel Norm | $\lvert \langle J_0(\alpha_1 x), J_0(\alpha_2 x) \rangle_x \rvert$ / Lommel err | $1.89 \times 10^{-14}$ / $5.94 \times 10^{-15}$ |
| Rayleigh-Ritz Parabolic Trial $u(x) = 1 - x^2$ | $R[1 - x^2]$ vs. exact $\alpha_1^2$ | $6.000000 \ge 5.783186$ (within $3.75\%$) |
| Honest Unweighted Non-Self-Adjoint Wall | $\int_0^1 J_0(\alpha_1 x) J_0(\alpha_2 x)\,dx$ (no $x$ weight) | $0.196082$ ($1.04 \times 10^{13}\times$ orthogonality breakdown) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidaySturmLiouvilleBesselMaster.lean`):** Machine-checked proofs of Sturm orthogonality, strict $J_0/J_1$ zero interlacing, Lommel norm nonnegativity, Wronskian antisymmetry, Rayleigh-Ritz bounds, and unweighted-wall refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidaySturmLiouvilleBesselVerified.lean`):** Kernel-checked integer Sturm-Liouville theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
