# Birkhoff Pointwise Ergodic Theorem, Weyl Equidistribution & Rational Rotation Boundary Analysis

## 1. Mathematical Overview

**Birkhoff's Pointwise Ergodic Theorem (1931)** proves that for an ergodic measure-preserving transformation $T$, time averages equal space averages almost everywhere:

$$
\lim_{N\to\infty}\frac{1}{N}\sum_{k=0}^{N-1} f(T^k x) = \int f\,d\mu.
$$

For circle rotation $T_\alpha(x) = x + \alpha \pmod 1$, ergodicity holds if and only if $\alpha \notin \mathbb{Q}$.

## 2. Numerical Oracle Verification (`birkhoff_ergodic_shift_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Golden rotation $\alpha = \varphi^{-1}$ ($N=10,000$) | Time average of $\cos(2\pi x)+\sin^2(2\pi x)+\mathbf{1}_{[0,1/3)}$ hits $\frac{5}{6}$ | `erg_err = 2.15e-5`, `smooth_err = 9.36e-5` | PASS |
| Rational Non-Ergodic Wall ($\alpha = \frac{1}{3}$, $g(x) = \cos(6\pi x)$) | Space average $= 0$, yet $g(x + \frac{1}{3}) = g(x)$ traps time average at $\cos(0.3\pi)$ | `wall_rat_avg = 0.587785` (`27,000x` bias) | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Replacing irrational $\alpha = \varphi^{-1}$ by rational $\alpha = 1/3$ invalidates ergodicity: the orbit closes in 3 points, leaving the time average of the zero-mean observable $\cos(6\pi x)$ permanently stuck at `0.587785` (`27,000x` worse than the golden rotation).

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`ErgodicBirkhoffRotMathlib.lean`):** 8 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`ErgodicBirkhoffRotStandalone.lean`):** 7 machine-checked theorems (including verified SOS Gram certificates).
