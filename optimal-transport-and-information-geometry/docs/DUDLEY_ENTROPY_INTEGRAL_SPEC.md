# Dudley Chaining Entropy Integral & Non-Donsker Critical Wall

## 1. Mathematical Overview

**Dudley's Entropy Integral Theorem (1967)** bounds the expected supremum of any centered sub-Gaussian process $\lbrace X_t \rbrace_{t \in T}$ by the metric-entropy integral

$$
\mathbb{E}\left[\sup_{t \in T} X_t\right] \le C \int_0^{\operatorname{diam}(T)} \sqrt{\ln N(T, d, \varepsilon)}\, d\varepsilon.
$$

For the $d$-dimensional Euclidean unit ball ($N(B_2^d, \varepsilon) \le (3/\varepsilon)^d$), the chaining integral scales strictly as $\sqrt{d}\, I(1)$ where $I(1) = \sqrt{\ln 3} + 3\sqrt{\pi}\bigl(1 - \Phi(\sqrt{2\ln 3})\bigr) \approx 1.415735$. Conversely, any non-Donsker class at the critical metric entropy exponent $\ln N(\varepsilon) = \varepsilon^{-2}$ makes $\sqrt{\ln N(\varepsilon)} = 1/\varepsilon$ non-integrable at $0$.

## 2. Numerical Oracle Verification (`dudley_entropy_integral_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Exact $M = 2$ Gaussian max | $\mathbb{E}[\max(g_1, g_2)] = 1/\sqrt{\pi}$ | `em2_err = 6.010e-13` | PASS |
| Finite-max bound ($M = 2..256$) | $\mathbb{E}[\max_{1..M} g_i] \le \sqrt{2\ln M}$ | `max_viols = 0/6`, `max_r = 0.8489` | PASS |
| Analytic Dudley integral $I(1)$ & $I(16)$ | $I(1) = 1.415735, I(16) = 4\,I(1) = 5.66294$ | `dud_err = 2.509e-13` | PASS |
| Non-Donsker Critical Wall ($\ln N = \varepsilon^{-2}$) | $\int_{\varepsilon_{\min}}^1 \varepsilon^{-1} d\varepsilon = \ln(1/\varepsilon_{\min}) \to \infty$ | `2.3026 -> 13.8155` (`6.0000x`, `err = 1.78e-15`) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

At the critical non-Donsker metric entropy $\ln N(\varepsilon) = \varepsilon^{-2}$, the truncated Dudley integral diverges logarithmically (`2.3026` at $\varepsilon_{\min} = 10^{-1}$ to `13.8155` at $10^{-6}$, exact `6.0000x` growth), certifying why chaining breaks down for $p \ge 2$ entropy classes.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayDudleyEntropyIntegralMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayDudleyEntropyIntegralVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
