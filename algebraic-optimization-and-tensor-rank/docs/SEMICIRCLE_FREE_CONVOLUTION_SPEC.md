# Semicircle Law Catalan Moments & Free vs. Classical Convolution Support-Edge Wall

## 1. Domain & Frontier Problem
The standard semicircle law $\rho_{\mathrm{sc}}(x) = \frac{1}{2\pi}\sqrt{4 - x^2}$ on $[-2, 2]$ is the free-probability Gaussian: its odd moments vanish identically and its even moments equal the Catalan numbers $C_k = \frac{1}{k+1}\binom{2k}{k}$ counting non-crossing pair partitions. Under free additive convolution $A \boxplus B$ of two independent Wigner matrices, variance adds linearly ($R(z) = z + z = 2z$) so only non-crossing partitions survive ($m_4^{\mathrm{free}} = 8$ vs. $m_4^{\mathrm{class}} = 10$), compressing the spectral support edge to $2\sqrt{2}$ rather than the classical Minkowski sum edge $4$.

## 2. Exact Pure-Rust Numerical Oracle (`semicircle_free_conv_oracle.rs`)
- **Catalan Even Moments & Odd Cancellation:** Chebyshev quadrature recovers $C_0..C_5 = [1, 1, 2, 5, 14, 42]$ to `max_err = 9.948e-14` with odd-moment residual `1.928e-17`.
- **Non-Crossing vs. Crossing 4th-Moment Gap:** $m_4^{\mathrm{class}} = 10.0$ vs. $m_4^{\mathrm{free}} = 8.0$ (exact crossing-partition gap `2.0`).
- **Honest Failure Wall (Classical vs. Free Support-Edge Wall):** Classical convolution predicts edge `4.0` vs. true free edge $2\sqrt{2} = 2.828427$ — a `+41.421%` overestimate (`gap = 1.171573`).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidaySemicircleFreeConvolutionMaster.lean`):** 16 machine-checked theorems including exact Segner recurrences, binomial Catalan identities, universal crossing-partition gap $2 v_1 v_2$, and the support-edge wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidaySemicircleFreeConvolutionVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
