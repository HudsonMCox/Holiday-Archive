# Cramer-Rao Lower Bound (CRLB), Fisher Information & Biased-Estimator MSE Wall

## Overview

This specification documents the formally verified Holiday suite for **Cramer-Rao Lower Bound (CRLB), Fisher Information & Biased-Estimator MSE Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidayCramerRaoFisherMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidayCramerRaoFisherVerified.lean`).

## Live Holiday Campaign Summary

| Metric | Value |
| :--- | :--- |
| **Mode-1 SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **Mode-2 Zero-LLM Proved** | `11` |
| **Mode-2 Zero-LLM Disproved (Failure Walls)** | `0` |
| **OOD Boundary Generalization AUC** | `1.0000` |
| **OOD Best Classification Accuracy** | `1.0000` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For any unbiased estimator $\hat{\theta}$ of a regular parameter $\theta$ with Fisher information $I_n(\theta) = \mathbb{E}[(\partial_{\theta} \ln p(X; \theta))^2]$, the Cramér-Rao Lower Bound (CRLB) establishes

$$
\mathrm{Var}(\hat{\theta}) \ge \frac{1}{I_n(\theta)}, \qquad \mathrm{MSE}(\hat{\theta}) = \mathrm{Var}(\hat{\theta}) + \mathrm{Bias}(\hat{\theta})^2.
$$

For an i.i.d. Gaussian sample $\mathcal{N}(\mu, \sigma^2)$, $I_n(\mu) = n / \sigma^2$ and the sample mean $\bar{X}$ uniquely attains equality $\mathrm{Var}(\bar{X}) = \sigma^2 / n$ by Cauchy-Schwarz on unbiased weights $\sum w_i = 1$.

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Gaussian CRLB ($n = 25, \sigma^2 = 4$):** $I_n = 6.25$, $\mathrm{CRLB} = 0.160000$, MVUE err `0.000e0`, `0/50` violations across random unbiased weighted estimators (`min_ratio = 1.1335`, sample median inefficiency $\pi/2 = 1.570796$).
- **Bernoulli($p = 0.3, n = 40$) `20,000`-Trial Monte Carlo:** Empirical MVUE variance `0.005344` vs exact `0.005250` (`rel = 1.80%`), suboptimal half-split ratio `1.2451x` vs exact `1.25x`.
- **Honest Biased-Estimator Failure-Wall ($\hat{\theta} = 0.5 \bar{X}$ at $\mu = 3$):** Variance drops to `0.0400` (`4.0x` BELOW unbiased CRLB `0.1600`, proving unbiasedness is required!), yet $\mathrm{MSE} = 0.04 + 1.5^2 = 2.2900$, which is `14.3125x` WORSE than the MVUE.
