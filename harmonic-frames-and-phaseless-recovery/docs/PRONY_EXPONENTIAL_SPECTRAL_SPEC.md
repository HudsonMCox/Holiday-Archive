# Prony Exponential Super-Resolution Spectral Method & Coalescing-Poles Wall

## 1. Domain & Frontier Problem
Prony's method recovers a $K$-component exponential sum $y_k = \sum_{j=1}^K c_j z_j^k$ algebraically from just $2K$ uniform samples — surpassing the classical Rayleigh Fourier resolution limit — by solving the $K\times K$ Hankel linear prediction system for the annihilating polynomial $\prod_j (z - z_j)$ followed by a Vandermonde amplitude solve. For $K = 2$, the exact Hankel determinant identity

$$
\det H = y_0 y_2 - y_1^2 = c_1 c_2 (z_1 - z_2)^2
$$

guarantees exact recovery whenever $z_1 \ne z_2$, yet reveals a severe quadratic ill-conditioning wall $O(\Delta z^2)$ when two poles coalesce.

## 2. Exact Pure-Rust Numerical Oracle (`prony_exponential_spectral_oracle.rs`)
- **Well-Separated Poles ($z_1 = 0.9, z_2 = 0.6, c_1 = 2.0, c_2 = 1.5$):** Recovers poles to `pole_err = 7.550e-15`, amplitudes to `amp_err = 1.332e-14`, and Hankel determinant $0.27$ to `err = 4.441e-16`.
- **Honest Failure Wall (Coalescing Poles $\Delta z = 10^{-4}$, Noise $10^{-6}$):** Hankel determinant collapses by $9 \times 10^6\times$ to `3.000e-8`, amplifying $10^{-6}$ noise on $y_2$ into `pole_err = 2.379716` (`2.38e6x` noise amplification!).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayPronyExponentialSpectralMaster.lean`):** 16 machine-checked theorems covering exact Hankel determinant positivity for distinct poles, 2-step & 3-step annihilating recurrences, exact Vandermonde recovery, and the coalescing-poles singularity wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayPronyExponentialSpectralVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
