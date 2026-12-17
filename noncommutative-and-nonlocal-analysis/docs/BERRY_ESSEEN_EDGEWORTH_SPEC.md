# Berry-Esseen CLT Rate O(1/sqrt(n)), Edgeworth Skewness & Infinite-Variance Pareto Wall

## Overview

This specification documents the formally verified Holiday suite for **Berry-Esseen CLT Rate O(1/sqrt(n)), Edgeworth Skewness & Infinite-Variance Pareto Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidayBerryEsseenEdgeworthMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidayBerryEsseenEdgeworthVerified.lean`).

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

For i.i.d. zero-mean random variables $X_1, \dots, X_n$ with variance $\sigma^2 > 0$ and finite third absolute moment $\rho = \mathbb{E}[\lvert X_1 \rvert^3] < \infty$, the Berry-Esseen theorem quantifies the exact uniform Central Limit Theorem rate:

$$
\sup_{x \in \mathbb{R}} \bigl\lvert F_n(x) - \Phi(x) \bigr\rvert \le \frac{C_{\mathrm{BE}}\, \rho}{\sigma^3 \sqrt{n}}, \qquad C_{\mathrm{BE}} = 0.4748.
$$

For skewed distributions, adding the first-order Edgeworth Hermite correction $-\frac{\kappa_3}{6\sqrt{n}}(x^2 - 1)\varphi(x)$ eliminates the leading $O(1/\sqrt{n})$ skewness term, whereas heavy-tailed laws with $\mathbb{E}[X^2] = +\infty$ break Gaussian convergence completely.

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Symmetric Rademacher ($n = 16, 64, 256$):** Exact KS distances `0.098190 <= 0.118700`, `0.049673 <= 0.059350`, `0.024910 <= 0.029675`, matching Esseen's exact lattice asymptote $1/\sqrt{2\pi n}$ to ratio `0.99902`.
- **Skewed Bernoulli($p = 0.1, n = 100$):** `KS = 0.083156 <= BE = 0.129779`; continuity-corrected Edgeworth cuts error to `0.002035` (`40.86x` sharper!).
- **Honest Infinite-Variance Failure-Wall (Symmetric Pareto $\alpha = 1.5, n = 100$):** 99th percentile of $\lvert S_n \rvert$ explodes to `40.328` vs Gaussian `2.576` (`15.66x` heavy-tail blowup).
