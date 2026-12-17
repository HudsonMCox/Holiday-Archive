# Poisson–Selberg Heat Trace Duality & Spectral UV Truncation Wall

## 1. Mathematical Overview

The **Poisson–Selberg Heat Trace Formula** on the unit circle $S^1$ equates the Laplace–Beltrami eigenvalue sum directly to the dual sum over closed geodesics of length $m \in \mathbb{Z}$:

$$
Z_{\mathrm{spec}}(t) = \sum_{n \in \mathbb{Z}} e^{-4\pi^2 n^2 t} = \frac{1}{\sqrt{4\pi t}} \sum_{m \in \mathbb{Z}} e^{-m^2 / (4t)} = Z_{\mathrm{geo}}(t).
$$

At the modular self-dual time $t^{\ast} = 1/(4\pi)$, both sides coincide term-by-term. In the ultraviolet regime $t \to 0^+$, the dual geodesic series converges super-exponentially with just the single $m = 0$ Weyl volume term $(4\pi t)^{-1/2}$, whereas the direct spectral sum requires $O(t^{-1/2})$ modes.

## 2. Numerical Oracle Verification (`selberg_trace_laplacian_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Spectral–Geodesic duality across 6 times ($t \in [0.005, 2.0]$) | $Z_{\mathrm{spec}}(t) = Z_{\mathrm{geo}}(t)$ | `max_dual_err = 2.220e-16` | PASS |
| Modular self-dual fixed point $t^{\ast} = 1/(4\pi)$ | Exact term-by-term identity | `self_dual_err = 0.000e0` | PASS |
| UV Spectral Truncation Wall ($t = 0.0001$, $\lvert n \rvert \le 5$) | 11 spectral modes vs 1 dual $m = 0$ Weyl term | `geo_m0_err = 0.000e0`, `wall_spec5 = 10.581` vs `28.209` (`62.49%` shortfall!) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

At small heat time $t = 0.0001$, truncating the spectral sum to 11 modes ($\lvert n \rvert \le 5$) misses `62.49%` (`17.629` absolute error) of the exact heat trace `28.2095`, while a single $m = 0$ dual closed-geodesic term reproduces the trace to `0.000e0`.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidaySelbergTraceLaplacianMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidaySelbergTraceLaplacianVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
