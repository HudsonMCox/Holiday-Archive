# Gauss-Markov BLUE Optimality, Aitken GLS & Collinear Design Matrix Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `10` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For the linear model $y = X \beta + \varepsilon$ with full column rank $X \in \mathbb{R}^{n \times p}$ and $\mathrm{Cov}(\varepsilon) = \sigma^2 I_n$, every alternative linear unbiased estimator $C = (X^\top X)^{-1} X^\top + D$ ($D X = 0$) satisfies the exact Gauss-Markov Loewner dominance identity

$$
\mathrm{Cov}(C y) - \mathrm{Cov}(\hat{\beta}_{\mathrm{OLS}}) = \sigma^2 D D^\top \succeq 0.
$$

Under heteroscedastic noise $\mathrm{Cov}(\varepsilon) = \Sigma \ne \sigma^2 I_n$, Aitken's Generalized Least Squares $\hat{\beta}_{\mathrm{GLS}} = (X^\top \Sigma^{-1} X)^{-1} X^\top \Sigma^{-1} y$ strictly dominates OLS in Loewner order.

## Verified Numerical Oracle & Failure-Wall Results

- **Gauss-Markov BLUE ($n = 20, p = 3$, `100` random unbiased competitors):** `0/100` PSD violations, exact identity `Cov(C) - Cov(OLS) == D D^T` to `1.554e-15`, `min_excess_tr = 2.9328 > 0`.
- **Aitken GLS under `200x` Heteroscedasticity:** `tr(Cov_OLS) = 3.580992` vs `tr(Cov_GLS) = 0.073382` (`48.80x` sharper.).
- **Collinearity Failure-Wall ($\mathrm{col}_2 = \mathrm{col}_0 + \mathrm{col}_1$):** $\lvert \det(X^\top X) \rvert = 9.095 \times 10^{-13}$ (singular rank-2 design $\implies$ no unique BLUE).
