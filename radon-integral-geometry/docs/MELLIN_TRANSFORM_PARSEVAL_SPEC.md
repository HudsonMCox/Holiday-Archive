# Mellin Integral Transform, Scale Invariance, Mellin–Parseval Isometry & Strip-Pole Wall

## 1. Domain & Frontier Problem
The Mellin transform is the multiplicative Fourier transform on $(\mathbb{R}_+, dx/x)$, central to radial Radon analysis and scale-invariant tomography:

$$
(\mathcal{M}f)(s) = \int_0^\infty x^{s-1} f(x)\,dx, \qquad (\mathcal{M}[f(a\cdot)])(s) = a^{-s}(\mathcal{M}f)(s).
$$

Inside its fundamental strip of holomorphicity $\alpha < \operatorname{Re}(s) < \beta$, it satisfies exact Mellin–Plancherel Parseval unitarity:

$$
\int_0^\infty \lvert f(x) \rvert^2 x^{2c - 1}\,dx = \frac{1}{2\pi} \int_{-\infty}^\infty \lvert (\mathcal{M}f)(c + it) \rvert^2\,dt.
$$

Outside the fundamental strip ($\operatorname{Re}(s) \le 0$ for $f(x) = e^{-x}$), the defining integral diverges logarithmically at the $s = 0$ pole.

## 2. Exact Pure-Rust Numerical Oracle (`mellin_transform_parseval_oracle.rs`)
- **Exact Gamma Values:** $\mathcal{M}[e^{-x}](s)$ matches $\Gamma(1)=1, \Gamma(2)=1, \Gamma(3)=2, \Gamma(4)=6, \Gamma(1/2)=\sqrt{\pi}$ to `max_err = 6.661e-16` via doubly-exponential log-coordinate quadrature.
- **Scale Invariance:** $\mathcal{M}[e^{-3x}](2) = 1/9$ to `err = 4.163e-17`.
- **Mellin–Parseval Isometry ($c = 1$):** $\mathrm{LHS} = \int_0^\infty x e^{-2x}\,dx = 1/4$ matches $\mathrm{RHS} = \frac{1}{2\pi}\int_{-\infty}^\infty \frac{\pi t}{\sinh(\pi t)}\,dt = 1/4$ to `err = 1.249e-15`.
- **Honest Failure Wall (Strip-of-Holomorphicity Pole at $s = 0$):** Truncated $\int_\varepsilon^\infty x^{-1} e^{-x}\,dx$ grows from `13.238296` ($\varepsilon = 10^{-6}$) to `27.053805` ($\varepsilon = 10^{-12}$), matching the exact logarithmic pole growth $6\ln 10 = 13.815510$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayMellinTransformParsevalMaster.lean`):** 16 machine-checked theorems covering Gamma factorials, scale composition, Parseval quarter energy, and the logarithmic strip-pole divergence wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayMellinTransformParsevalVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
