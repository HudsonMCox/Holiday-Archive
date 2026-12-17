# Young's Convolution Inequality, Sharp Beckner Constant & Violated-Exponent Boundary Analysis

## 1. Mathematical Overview

For exponents $1 \le p, q, r \le \infty$ satisfying $1 + \frac{1}{r} = \frac{1}{p} + \frac{1}{q}$, **Young's Convolution Inequality** with the **Sharp Beckner–Brascamp–Lieb Constant** states:

$$
\lVert f \ast g \rVert_r \le C_{p,q,r} \lVert f \rVert_p \lVert g \rVert_q, \qquad C_{4/3, 4/3, 2} = \frac{2}{3^{3/4}} \approx 0.87738268 < 1
$$

with exact equality attained uniquely by Gaussians.

## 2. Numerical Oracle Verification (`young_conv_inequality_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Sharp Beckner Gaussian saturation ($p=q=4/3, r=2$) | $C_{4/3,4/3,2} = 2 / 3^{3/4} = 0.87738268$ | `gauss_ratio = 0.87738268`, `beckner_err = 2.331e-15` | PASS |
| Non-Gaussian oscillatory & $L^1 \ast L^2 \to L^2$ | Strictly below $C_{4/3,4/3,2}$; $2^{-1/4}$ exact for Gaussian $L^1 \ast L^2$ | `osc_ratio = 0.709600 < 0.8774`, `l1_l2_err = 8.882e-16` | PASS |
| Violated-Exponent Wall ($p = q = r = 2$) | $1/p + 1/q = 1 < 3/2 = 1 + 1/r \implies \sqrt{2L/3} \to \infty$ | `wall_r1 = 0.8165 -> r100 = 8.1650 -> r10000 = 81.6497` (`100.0x` blowup) | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Violating the Hölder scaling balance $1 + 1/r = 1/p + 1/q$ (e.g., attempting $L^2 \ast L^2 \to L^2$) invalidates uniform boundedness: for boxcar functions $\mathbf{1}_{[0,L]}$, the convolution norm ratio grows unconditionally as $\sqrt{2L/3}$ (`100.0x` blowup from $L=1$ to $L=10{,}000$).

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`YoungConvInequalityMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`YoungConvInequalityStandalone.lean`):** 11 machine-checked theorems (including verified SOS Gram certificates).
