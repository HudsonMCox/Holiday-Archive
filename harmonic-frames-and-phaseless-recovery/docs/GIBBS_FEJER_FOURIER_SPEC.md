# Wilbraham-Gibbs Persistent Fourier Overshoot (8.95%) vs Fejer Cesaro Positivity

## Overview

This specification documents the formally verified Holiday suite for **Wilbraham-Gibbs Persistent Fourier Overshoot (8.95%) vs Fejer Cesaro Positivity**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidayGibbsFejerFourierMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidayGibbsFejerFourierVerified.lean`).

## Live Holiday Campaign Summary

| Metric | Value |
| :--- | :--- |
| **Mode-1 SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **Mode-2 Zero-LLM Proved** | `9` |
| **Mode-2 Zero-LLM Disproved (Failure Walls)** | `0` |
| **OOD Boundary Generalization AUC** | `1.0000` |
| **OOD Best Classification Accuracy** | `1.0000` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

At a jump discontinuity of height $2$, Dirichlet Fourier partial sums $S_N(x)$ exhibit persistent Wilbraham-Gibbs overshoot that NEVER vanishes as $N \to \infty$:

$$
\lim_{N \to \infty} S_N\!\left(\frac{\pi}{2 N}\right) = \frac{2}{\pi} \mathrm{Si}(\pi) \approx 1.178980 \qquad (+8.949\% \text{ of jump}),
$$

whereas Fejér Cesàro averaging $\sigma_N(x) = \frac{1}{N}\sum_{m=1}^N S_m(x)$ uses the non-negative Fejér kernel $F_N \ge 0$ to eliminate overshoot completely ($\lvert \sigma_N(x) \rvert \le 1$).

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Persistent Wilbraham-Gibbs Overshoot:** $S_{50} = 1.179013$, $S_{200} = 1.178982$, $S_{1000} = 1.178979828$ (matches exact `(2/pi) Si(pi)` to `8.333e-8`).
- **Fejér Cesàro Non-Overshoot (`N = 400`, `1,999` grid pts):** `Fejer max = 0.998408 <= 1.0` (`0` violations) vs `Dirichlet max = 1.178982`.
- **Honest $L_\infty$ vs $L_2$ Failure-Wall (`N = 1000`):** Persistent $\lVert S_{1000} - f \rVert_\infty \ge 0.178980$ (`> 900x` larger than vanishing $L_2^2$ tail `1.986e-4`).
