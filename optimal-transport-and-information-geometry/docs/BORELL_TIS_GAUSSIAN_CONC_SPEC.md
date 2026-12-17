# Borell–TIS Gaussian Concentration, Poincaré Variance & Non-Lipschitz Quadratic Wall

## 1. Domain & Frontier Problem
The Borell–TIS / Sudakov–Tsirelson inequality guarantees that every $1$-Lipschitz function $f$ of a standard Gaussian vector $g \sim \mathcal{N}(0, I_d)$ obeys universal sub-Gaussian concentration and Poincaré variance control:

$$
\mathbb{P}\!\left(f(g) - \mathbb{E}[f(g)] \ge t\right) \le e^{-t^2/2}, \qquad \operatorname{Var}(f(g)) \le 1.
$$

For $f(g) = \lVert g \rVert_2$ in $\mathbb{R}^2$ (Rayleigh $\chi_2$), the survival tail is exact $e^{-(\sqrt{\pi/2}+t)^2/2} \le e^{-t^2/2}$. Dropping the global Lipschitz hypothesis — as in $q(g) = \lVert g \rVert_2^2$ ($\chi_2^2 = \mathrm{Exp}(1/2)$) — breaks sub-Gaussian decay catastrophically into heavy sub-exponential tails $e^{-t/2}$.

## 2. Exact Pure-Rust Numerical Oracle (`borell_tis_gaussian_oracle.rs`)
- **1-Lipschitz Rayleigh $\lVert g \rVert_2$:** $\mu = \sqrt{\pi/2} = 1.253314$ (`err = 5.551e-15`), $\operatorname{Var} = 2 - \pi/2 = 0.429204 \le 1$ (`err = 1.570e-13`), `0/5` Borell–TIS violations (`94.19x` safety margin at $t = 3$).
- **Honest Failure Wall (Non-Lipschitz $R^2$ at $t = 8$):** True tail $e^{-5} = 6.738 \times 10^{-3}$ exceeds the naive sub-Gaussian bound $e^{-32} = 1.266 \times 10^{-14}$ by exact $e^{27} = 5.320 \times 10^{11}\times$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayBorellTisGaussianConcMaster.lean`):** 16 machine-checked theorems including strict Rayleigh exponent dominance, reverse triangle $1$-Lipschitzness, and general $(t+2)/2 < t^2/2$ non-Lipschitz tail breakdown for $t > 2$ (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayBorellTisGaussianConcVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
