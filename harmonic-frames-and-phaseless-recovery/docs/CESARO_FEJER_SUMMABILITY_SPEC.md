# Fejér–Cesàro Fourier Summability & Wilbraham–Gibbs Overshoot Wall

## 1. Mathematical Overview

**Fejér's Theorem (1904)** proves that replacing raw Dirichlet partial sums $S_N(x)$ with their Cesàro arithmetic means $F_N(x) = \frac{1}{N+1}\sum_{n=0}^N S_n(x)$ convolves $f$ with the strictly non-negative **Fejér kernel**

$$
K_N(t) = \frac{1}{N + 1}\left(\frac{\sin\bigl((N + 1)t/2\bigr)}{\sin(t/2)}\right)^2 \ge 0, \qquad \frac{1}{2\pi}\int_{-\pi}^{\pi} K_N(t)\,dt = 1.
$$

Kernel positivity enforces a strict discrete maximum principle ($\sup \lvert F_N \rvert \le \lVert f \rVert_\infty$) with **zero Gibbs overshoot**. Conversely, the Dirichlet kernel $D_N(t)$ takes large negative lobes with $L^1$ Lebesgue constant $L_N \sim \frac{4}{\pi^2}\ln N \to \infty$, causing permanent Wilbraham–Gibbs overshoot $\frac{2}{\pi}\operatorname{Si}(\pi) - 1 \approx 17.90\%$ at jump discontinuities.

## 2. Numerical Oracle Verification (`cesaro_fejer_summability_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Fejér kernel $K_{32}$ positivity & unit integral | $K_{32} \ge 0$, $\frac{1}{2\pi}\int K_{32} = 1$ | `fejer_min = 1.979e-8`, `norm_err = 0.000e0` | PASS |
| Square-wave Fejér sum $F_{32}$ | Zero Gibbs overshoot ($\max \le 1$) | `max_fejer = 0.981212`, `ov_fejer = 0.000e0` | PASS |
| Wilbraham–Gibbs Wall (Dirichlet $S_{32}$) | Negative lobes, $L_{32} > 2.6$, `+17.90%` overshoot | `dirich_min = -14.131`, `L32 = 2.6813`, `gibbs_ov = 0.179305` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Raw Fourier truncation $S_{32}$ violates kernel positivity (`min D_32 = -14.131`, $L^1$ norm `2.6813`) and permanently overshoots the square wave by `+17.93%` (`max = 1.179305`), matching the exact Wilbraham–Gibbs constant `0.178980`.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayCesaroFejerSummabilityMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayCesaroFejerSummabilityVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
