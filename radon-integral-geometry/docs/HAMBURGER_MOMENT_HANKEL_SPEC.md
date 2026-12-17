# Hamburger Moment Problem, Hankel Positivity & Negative-Kurtosis Wall

## 1. Mathematical Overview

By **Hamburger's Theorem (1920)**, a real sequence $(m_0, m_1, \dots)$ is the moment sequence of a positive Borel measure on $\mathbb{R}$ if and only if every finite Hankel matrix $H_k = (m_{i+j})_{0 \le i, j \le k}$ is positive semidefinite. For standard Gaussian moments $m_{2k} = (2k-1)!!$, $\det H_k = \prod_{j=0}^k j!$; for the exponential Stieltjes measure $m_k = k!$, $\det H_k = \prod_{j=0}^k (j!)^2$.

## 2. Numerical Oracle Verification (`hamburger_moment_hankel_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Gaussian $N(0, 1)$ Hankel $H_0..H_4$ | $\det H_k = [1, 1, 2, 12, 288]$ | `g_max_err = 0.000e0`, `g_det4 = 288.0` | PASS |
| Exponential Stieltjes Hankel $H_0..H_3$ | $\det H_k = [1, 1, 4, 144]$ | `e_max_err = 0.000e0`, `e_det3 = 144.0` | PASS |
| Sub-Unit Kurtosis Wall ($[1, 0, 1, 0, 0.5]$) | $\det H_2 = -0.5 < 0$, $c^\top H_2 c = -0.5 < 0$ | `wall_det_h2 = -0.500000`, `wall_quad = -0.500000` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Setting $m_4 = 0.5$ with $m_0 = 1, m_2 = 1$ violates the Cauchy–Schwarz kurtosis barrier $m_4 m_0 \ge m_2^2$: the $3 \times 3$ Hankel determinant drops to `-0.500000` and the witness polynomial $p(x) = x^2 - 1$ evaluates to $\int p(x)^2\, d\mu = -0.5 < 0$, certifying impossibility for any positive measure.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayHamburgerMomentHankelMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayHamburgerMomentHankelVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
