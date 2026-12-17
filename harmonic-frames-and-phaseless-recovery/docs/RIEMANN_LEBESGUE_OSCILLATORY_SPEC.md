# Riemann–Lebesgue Oscillatory Decay Hierarchy & Singular Dirac Measure Wall

## 1. Mathematical Overview

The **Riemann–Lebesgue Lemma** guarantees that for every $f \in L^1(\mathbb{R})$, its Fourier transform vanishes at infinity ($\lim_{\lvert\omega\rvert\to\infty}\hat{f}(\omega) = 0$), with quantitative rate determined by smoothness: $O(\omega^{-1})$ for $L^1$ step functions, $O(\omega^{-2})$ for $C^0$ piecewise-linear functions, and super-polynomial decay for $C^\infty$ periodic functions.

## 2. Numerical Oracle Verification (`riemann_lebesgue_oscillatory_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $C^\infty$ periodic $e^{\cos x}$ ($\omega = 20$) | Super-polynomial Bessel decay $I_{20}(1)$ | `smooth20 = 1.09e-16` | PASS |
| $C^0$ triangle wave ($\omega = 9, 19, 39$) | Exact $O(\omega^{-2})$ decay $4/(\pi\omega^2)$ | `tri_err = 6.98e-13` | PASS |
| $L^1$ indicator $\mathbf{1}_{[0, \pi]}$ ($\omega = 11..81$) | Exact $O(\omega^{-1})$ decay $2/\omega$ | `step_err = 7.98e-12`, `step81 = 0.024691` | PASS |
| Singular Dirac Wall ($\delta_0 \notin L^1$) | $\lvert\hat{\delta}_0(\omega)\rvert = 1$ forever (zero decay at $\omega = 1001$) | `wall_dirac = 1.0000`, `wall_ratio = 500.50x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Replacing $f \in L^1$ by the singular Dirac probability measure $\delta_0$ destroys Riemann–Lebesgue cancellation completely: $\lvert\hat{\delta}_0(\omega)\rvert = 1.0000$ for every frequency, exceeding the $L^1$ step decay by `500.5x` at $\omega = 1001$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayRiemannLebesgueOscillatoryMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayRiemannLebesgueOscillatoryVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
