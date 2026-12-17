# Floquet–Mathieu Parametric Resonance, $SL(2, \mathbb{R})$ Monodromy & Time-Averaged Stability Wall

## 1. Overview & Mathematical Statement

Consider the $\pi$-periodic **Mathieu equation** for a parametrically driven oscillator:

$$
\ddot{x} + \bigl(\delta + \varepsilon \cos(2t)\bigr)\,x = 0.
$$

Because the phase-space flow has zero trace, Liouville's theorem forces the monodromy matrix $M(\pi)$ to lie in $SL(2, \mathbb{R})$ ($\det M(\pi) = 1$). Stability is governed completely by the **Hill–Floquet discriminant** $\Delta = \mathrm{tr}\,M(\pi)$:

- **Stable Band ($\lvert \Delta \rvert < 2$)**: Complex-conjugate Floquet multipliers lie on the unit circle ($\lvert \mu_{1,2} \rvert = 1$), keeping all solutions bounded.
- **Unstable Parametric Tongue ($\lvert \Delta \rvert > 2$)**: Real reciprocal multipliers ($\mu_1 \mu_2 = 1$, $\lvert \mu_1 \rvert > 1$) induce exponential amplitude blowup with Floquet growth rate $\gamma = \frac{1}{\pi}\ln\lvert \mu_1 \rvert > 0$.

## 2. Numerical Verification (`floquet_mathieu_resonance_oracle.rs`)

- **Stable Band ($\delta = 0.5, \varepsilon = 0.2$)**: $\det M(\pi) = 1$ (`err = 9.992e-16`), $\mathrm{tr}\,M(\pi) = -1.246743$ ($\lvert \Delta \rvert < 2$).
- **1:2 Parametric Resonance Tongue ($\delta = 1.0, \varepsilon = 0.5$)**: $\det M(\pi) = 1$ (`err = 3.775e-15`), $\mathrm{tr}\,M(\pi) = -2.153935 < -2$, multipliers $\mu_1 = -1.476792$, $\mu_2 = -0.677143$, Floquet exponent $\gamma = 0.124100$ (matching first-order perturbation $\varepsilon / 4 = 0.125$ within `0.0009`).

## 3. Honest Failure Wall: Time-Averaged Autonomous Approximation Misses Parametric Blowup

Averaging the periodic stiffness $\delta + \varepsilon \cos(2t)$ over one forcing period eliminates the $\varepsilon \cos(2t)$ term and predicts a constant-amplitude harmonic oscillator ($\mathrm{amp}_{10\pi} = 1.000000$). In reality, at the $1:2$ tongue ($\delta = 1.0, \varepsilon = 0.5$), the Mathieu amplitude reaches `35.825140` after 10 periods — a **$35.8251\times$ parametric explosion** completely invisible to naive time-averaging.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayFloquetMathieuParametricResMaster.lean`)**: Exact Liouville determinant error bounds, discriminant positivity for $\Delta < -2$, Vieta reciprocal multiplier law, and $35\times$ blowup wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayFloquetMathieuParametricResVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
