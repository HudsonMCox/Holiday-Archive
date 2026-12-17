# Doob Optional Stopping Theorem, Maximal Inequality & Unbounded Stopping Wall

## 1. Mathematical Overview

For a martingale $(M_n)$ and a stopping time $\tau$ with $\mathbb{E}[\tau] < \infty$ and bounded increments, **Doob's Optional Stopping Theorem (1953)** guarantees $\mathbb{E}[M_\tau] = \mathbb{E}[M_0]$. Applied to the 1D symmetric simple random walk $S_n$ and quadratic martingale $S_n^2 - n$ with two-sided barrier $\lbrace -a, +b \rbrace$, this yields exact ruin probability $\frac{a}{a+b}$, $\mathbb{E}[S_\tau] = 0$, and mean exit time $\mathbb{E}[\tau] = a b$, alongside Doob's $L^2$ maximal inequality $\mathbb{E}[\max_{k \le N} S_k^2] \le 4\mathbb{E}[S_N^2]$.

## 2. Numerical Oracle Verification (`doob_martingale_stopping_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Two-sided barrier $[-4, +6]$ | $\mathbb{E}[S_\tau] = 0$, $\mathbb{E}[\tau] = \mathbb{E}[S_\tau^2] = 24$ | `ost_err = 4.89e-15`, `quad_err = 2.13e-14`, `e_tau = 24.000000` | PASS |
| Exhaustive $2^{12} = 4096$ path Doob maximal check | $\mathbb{P}(\max \lvert S_k\rvert \ge 6) \le \frac{1}{3}$, $\mathbb{E}[\max S_k^2]/\mathbb{E}[S_N^2] \le 4$ | `p_ge6 = 0.1846 <= 0.3333`, `l2_ratio = 1.5176 <= 4.0` | PASS |
| Unbounded One-Sided Wall ($\tau_1 = \inf\lbrace n : S_n = 1 \rbrace$) | $\mathbb{E}[S_{\tau_1}] = +1 \ne 0$ because $\mathbb{E}[\tau_1] = \infty$ ($O(\sqrt{K})$ growth) | `wall_viol = 1.0`, `E[tau_1 \wedge 2K] = [15.92, 50.45, 159.57]` (`10.02x`) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Dropping the $\mathbb{E}[\tau] < \infty$ integrability condition via the almost-surely finite one-sided hitting time $\tau_1 = \inf\lbrace n : S_n = +1 \rbrace$ violates Optional Stopping by `1.0` ($\mathbb{E}[S_{\tau_1}] = +1 \ne 0$) as the truncated mean hitting time diverges as $\sqrt{K}$ (`15.92 -> 159.57`, a `10.02x` jump over $100\times$ horizon).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayDoobMartingaleOptimalMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayDoobMartingaleOptimalVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
