# Diagonal Padé $[2/2]$ Rational Approximant, $A$-Stability & Spurious Real-Axis Pole Wall

## 1. Domain & Frontier Problem
The diagonal Padé $[2/2]$ rational approximant to $e^x$,

$$
R_{2,2}(x) = \frac{1 + \frac{x}{2} + \frac{x^2}{12}}{1 - \frac{x}{2} + \frac{x^2}{12}},
$$

matches the Taylor series of $e^x$ through $O(x^4)$ while preserving exact reciprocal symmetry $R_{2,2}(-x) = 1/R_{2,2}(x)$, exact imaginary-axis $A$-stability $\lvert R_{2,2}(iy) \rvert \equiv 1$, and strict denominator positivity $1 - \frac{x}{2} + \frac{x^2}{12} = \frac{(x-3)^2}{12} + \frac{1}{4} \ge \frac{1}{4}$ on all of $\mathbb{R}$. By contrast, lower-order diagonal Padé $[1/1]$ ($R_{1,1}(x) = \frac{1 + x/2}{1 - x/2}$) creates a spurious real-axis pole at $x = 2$ where $e^x$ is completely entire.

## 2. Exact Pure-Rust Numerical Oracle (`pade_rational_approximant_oracle.rs`)
- **Superior Rational Accuracy:** Beats degree-4 Taylor $T_4(x)$ by `3.91x` at $x = 0.5$ (`7.262e-5` vs. `2.838e-4`) and `2.49x` at $x = 1.0$ (`3.996e-3` vs. `9.948e-3`).
- **Exact Structural Invariants:** Reciprocal error `1.110e-16`, imaginary-axis $A$-stability $\lvert R_{2,2}(iy) \rvert^2$ error `0.000e0`, minimum denominator `0.250000` (exact $1/4$).
- **Honest Failure Wall (Spurious Pole of $R_{1,1}$ at $x = 2$):** $R_{1,1}(1.999) = +3999.0$ (`541.2x` larger than $e^2 = 7.3891$) and flips discontinuously to $R_{1,1}(2.001) = -4001.0$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayPadeRationalApproximantMaster.lean`):** 16 machine-checked theorems including complete-the-square denominator positivity, exact reciprocal product $1$, exact $O(x^5)$ Taylor-matching polynomial identity, and the spurious pole wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayPadeRationalApproximantVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
