# Hilbert Transform, Kramers–Kronig Causality & $L^\infty$ Jump Blowup Wall

## 1. Mathematical Overview

The **Hilbert Transform** $\mathcal{H}[f](x) = \frac{1}{\pi}\mathrm{p.v.}\int_{\mathbb{R}} \frac{f(t)}{x - t}\,dt$ (Fourier multiplier $-i\operatorname{sgn}(\xi)$) is a skew-adjoint $L^2$ isometry ($\lVert \mathcal{H}f \rVert_2 = \lVert f \rVert_2$, $\mathcal{H}^2 = -I$, $\langle f, \mathcal{H}f \rangle = 0$) that maps real absorption spectra to dispersive **Kramers–Kronig** conjugate pairs and projects onto causal Hardy $H^2$ analytic signals $f + i\mathcal{H}f$.

## 2. Numerical Oracle Verification (`hilbert_transform_kramers_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Periodic DFT Hilbert ($N = 64$) | $\lVert \mathcal{H}f \rVert_2 = \lVert f \rVert_2$, $\mathcal{H}^2 f = -f$, $\langle f, \mathcal{H}f \rangle = 0$ | `iso_err = 7.11e-15`, `anti_inv = 2.74e-14`, `orth = 6.33e-15` | PASS |
| Hardy $H^2$ causality | Zero negative-frequency energy in $f + i\mathcal{H}f$ | `hardy_neg = 0.000e0` | PASS |
| Kramers–Kronig Lorentzian pair at $x = 2$ | $\mathcal{H}[(1+t^2)^{-1}](2) = 2/5 = 0.4$ | `kk_err = 2.776e-16` | PASS |
| $L^\infty$ Unboundedness Wall ($\mathbf{1}_{[-1, 1]}$) | $\frac{1}{\pi}\ln\lvert\frac{x+1}{x-1}\rvert \to \infty$ at $x = 1 - \delta$ | `1.685 -> 4.618 -> 9.016` ($\delta = 10^{-2}..10^{-12}$) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Although $\mathcal{H}$ is bounded on every $L^p$ ($1 < p < \infty$), it fails to map $L^\infty \to L^\infty$: on the unit-height indicator $\mathbf{1}_{[-1, 1]}$, $\mathcal{H}f$ diverges logarithmically at the jump discontinuities, reaching `9.0159x` $\lVert f \rVert_\infty$ at $\delta = 10^{-12}$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayHilbertTransformKramersMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayHilbertTransformKramersVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
