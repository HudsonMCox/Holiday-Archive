# Arnold Cat Map $SL(2, \mathbb{Z})$ Mixing, Lucas Periodic Orbits & Discrete Pixel-Torus Recurrence Wall

## 1. Overview & Mathematical Statement

**Arnold's Cat Map** is the hyperbolic toral automorphism $T(x, y) = A(x, y) \bmod 1$ on $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$ induced by the symmetric unimodular matrix

$$
A = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \in SL(2, \mathbb{Z}), \qquad \det A = 1, \quad \mathrm{tr}\,A = 3.
$$

Its eigenvalues are the squared golden-ratio conjugates $\lambda_{\pm} = \frac{3 \pm \sqrt{5}}{2} = \varphi^{\pm 2}$, giving exact Lyapunov exponents $\pm 2\ln\varphi \approx \pm 0.962423650119$ and exact Kolmogorov–Sinai metric entropy $h_{\mathrm{KS}} = 2\ln\varphi$.

For every $n \ge 1$, the exact count of $n$-periodic orbits on $\mathbb{T}^2$ satisfies the Artin–Mazur / Lucas identity

$$
N_n = \lvert \det(A^n - I) \rvert = \mathrm{tr}(A^n) - 2 = L_{2n} - 2 \in \lbrace 1, 5, 16, 45, 121, 320, \dots \rbrace.
$$

Because every nonzero Fourier mode $k \in \mathbb{Z}^2 \setminus \lbrace 0 \rbrace$ is stretched exponentially along the unstable eigendirection, correlations $\langle f \circ T^n, g \rangle$ of trigonometric polynomials decay to exact zero in finite steps.

## 2. Numerical Verification (`arnold_cat_mixing_oracle.rs`)

- **Spectral Identity**: $\lvert \lambda_+ - \varphi^2 \rvert = 0.000\text{e}0$, $\lvert \lambda_+ \lambda_- - 1 \rvert = 1.110\text{e-}16$.
- **Exact Periodic Orbit Counts ($n = 1, \dots, 6$)**: `[1, 5, 16, 45, 121, 320]`, matching $L_{2n} - 2$ with zero error.
- **Exact Fourier Mixing**: For $f(x, y) = \cos(2\pi x)$ and $g(x, y) = \cos(2\pi(2x + y))$, $\langle f \circ T^1, g \rangle = 0.500000000000$ (`err = 1.110e-16`), and $\max_{2 \le n \le 6} \lvert \langle f \circ T^n, g \rangle \rvert = 1.649 \times 10^{-16}$.

## 3. Honest Failure Wall: Discrete Pixel-Torus Poincaré Recurrence (Dyson–Falk)

Restricting Arnold's Cat Map to any finite rational pixel lattice $(\mathbb{Z} / N\mathbb{Z})^2$ completely destroys continuous-torus mixing: the map becomes a strictly periodic bijection with exact Dyson–Falk period $\Pi(N) \le 6N$:

- $\Pi(10) = 30$, $\Pi(12) = 12$, $\Pi(100) = 150$.
- Iterating $A^{30} \bmod 10$ across all $100$ points of $(\mathbb{Z}/10\mathbb{Z})^2$ restores every single state identically (`exact_10x10_mismatch = 0`).

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayArnoldCatErgodicMixingMaster.lean`)**: Exact $SL(2, \mathbb{Z})$ determinant & trace, characteristic polynomial square completion, exact Lucas periodic-orbit counts $N_1, \dots, N_6$, mixing decay, and discrete-period bounds (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayArnoldCatErgodicMixingVerified.lean`)**: 15 integer core theorems (including $\det(A^n - I) = 2 - \mathrm{tr}(A^n)$ for all $SL(2)$ matrices) + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
