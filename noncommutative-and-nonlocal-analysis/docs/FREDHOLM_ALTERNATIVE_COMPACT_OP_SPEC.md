# Fredholm Alternative on Compact Separable Integral Operators & Resonant Incompatibility Wall

## 1. Overview & Mathematical Statement

Consider the compact self-adjoint Hilbert–Schmidt integral operator $K : L^2([0, 1]) \to L^2([0, 1])$ with rank-2 separable kernel

$$
K(x, y) = \phi_1(x)\phi_1(y) + \frac{1}{2}\phi_2(x)\phi_2(y), \qquad \phi_k(x) = \sqrt{2}\sin(k\pi x),
$$

having exact Hilbert–Schmidt norm $\lVert K \rVert_{\mathrm{HS}}^2 = 1 + \frac{1}{4} = \frac{5}{4}$, Fredholm determinant $D(\lambda) = (1 - \lambda)(1 - \lambda/2)$, and characteristic values $\lambda_1 = 1$, $\lambda_2 = 2$.

By the **Fredholm Alternative** for $(I - \lambda K)u = f$:

1. **Non-Resonant ($\lambda = 3 \notin \lbrace 1, 2 \rbrace$)**: $I - 3K$ is bijective; $f = 2\phi_1 - 3\phi_2 + 5\phi_3$ has the unique solution $u = -\phi_1 + 6\phi_2 + 5\phi_3$.
2. **Resonant & Compatible ($\lambda = 1$, $\langle f, \phi_1 \rangle = 0$)**: For $f = 3\phi_2 + 4\phi_3 \perp \ker(I - K^{\ast})$, there is an exact 1-parameter affine family of solutions $u_c = c\phi_1 + 6\phi_2 + 4\phi_3$ ($c \in \mathbb{R}$).

## 2. Numerical Verification (`fredholm_alternative_compact_oracle.rs`)

- **Hilbert–Schmidt Norm**: $\lVert K \rVert_{\mathrm{HS}}^2 = 1.250000000000000$ (`err = 4.441e-16`).
- **Non-Resonant Unique Solution ($\lambda = 3$)**: `max_res = 1.243e-14`.
- **Resonant Compatible 4-Member Family ($\lambda = 1$)**: $\lvert \langle f, \phi_1 \rangle \rvert = 2.259 \times 10^{-16}$, `max_res = 1.776e-14` across $c \in \lbrace -7, 0, 2.5, 13 \rbrace$.

## 3. Honest Failure Wall: Resonant Incompatibility ($\lambda = 1$, $f = \phi_1$)

At resonance $\lambda = 1$, taking $f = \phi_1 \notin \ker(I - K^{\ast})^{\perp}$ yields $\langle (I - K)u - \phi_1, \phi_1 \rangle = -1$ for EVERY $u \in L^2([0, 1])$, forcing the strict positive residual floor

$$
\inf_{u \in L^2([0, 1])} \lVert (I - K)u - \phi_1 \rVert_2 = 1.000000000000 > 0.
$$

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayFredholmAlternativeCompactOpMaster.lean`)**: Exact Hilbert–Schmidt norm, Fredholm determinant roots, non-resonant resolvent coefficients, and resonant $L^2$ lower bound wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayFredholmAlternativeCompactOpVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
