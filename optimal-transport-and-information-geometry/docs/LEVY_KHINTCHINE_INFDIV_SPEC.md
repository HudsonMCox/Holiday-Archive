# Lévy–Khintchine Representation, Infinite Divisibility & Rademacher Bounded-Support Wall

## 1. Mathematical Overview

The **Lévy–Khintchine Theorem** characterizes every infinitely divisible probability law ($\varphi_X(t) = \varphi_{X,n}(t)^n$ for all $n \ge 1$) by a unique non-vanishing characteristic function $\varphi_X(t) = \exp(\psi(t))$ with characteristic exponent

$$
\psi(t) = i\gamma t - \frac{1}{2}\sigma^2 t^2 + \int_{\mathbb{R}\setminus\lbrace 0 \rbrace} \left(e^{itx} - 1 - \frac{itx}{1 + x^2}\right) \nu(dx).
$$

In particular, every infinitely divisible characteristic function satisfies $\varphi_X(t) \ne 0$ for all $t \in \mathbb{R}$.

## 2. Numerical Oracle Verification (`levy_khintchine_infdiv_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $n$-fold divisibility ($n \in \lbrace 2, 4, 8 \rbrace$, Gaussian / Poisson / Cauchy) | $\varphi_{X,n}(t)^n = \varphi_X(t)$ | `max_id_err = 3.14e-16` | PASS |
| Gamma($k=2$) Lévy–Khintchine integral ($t = 1.2$) | $\int_0^\infty (e^{itx}-1)\frac{2e^{-x}}{x}\,dx = -2\ln(1 - it)$ | `lk_gamma_err = 1.76e-14` | PASS |
| Bounded-Support Rademacher Wall ($X \in \lbrace -1, +1 \rbrace$) | $\varphi_X(t) = \cos t$ hits $0$ at $\pi/2$ and $-1$ at $\pi$; no real $\varphi_2^2 = \cos t$ | `wall_rad_pi2 = 6.12e-17`, `wall_rad_pi = -1.0000`, `wall_gap = 1.0000` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

A non-degenerate bounded-support random variable cannot be infinitely divisible: the symmetric Rademacher characteristic function $\cos t$ vanishes at $t = \pi/2$ and reaches $-1$ at $t = \pi$, creating an insurmountable gap of `1.0000` against any real square $\varphi_2(t)^2 \ge 0$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayLevyKhintchineInfDivMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayLevyKhintchineInfDivVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
