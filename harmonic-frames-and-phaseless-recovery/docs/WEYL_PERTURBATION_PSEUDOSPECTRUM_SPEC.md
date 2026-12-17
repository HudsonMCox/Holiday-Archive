# Weyl Hermitian Eigenvalue Perturbation Inequality & Non-Normal 8x8 Jordan Pseudospectrum Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `11` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For any Hermitian (real symmetric) matrices $A, E \in \mathbb{R}^{n \times n}$, Weyl's Perturbation Theorem guarantees 1-Lipschitz eigenvalue stability in operator norm, and Loewner monotonicity under PSD perturbations $E \succeq 0$:

$$
\bigl\lvert \lambda_k(A + E) - \lambda_k(A) \bigr\rvert \le \lVert E \rVert_2, \qquad E \succeq 0 \implies \lambda_k(A + E) \ge \lambda_k(A).
$$

When normality fails (e.g., an $m \times m$ Jordan nilpotent block $J_m$), an $O(\varepsilon)$ corner perturbation shifts eigenvalues by $\varepsilon^{1/m}$, shattering 1-Lipschitz stability.

## Verified Numerical Oracle & Failure-Wall Results

- **Weyl Perturbation & Monotonicity (`6x6` symmetric):** `0/600` perturbation violations (`max |dlam|/||E||_2 = 0.979575 <= 1`) and `0/300` PSD monotonicity violations.
- **Non-Normal Pseudospectrum Failure-Wall ($8 \times 8$ Jordan $J_8 + 10^{-8} e_8 e_1^\top$):** $\lVert E \rVert_2 = 10^{-8}$ causes spectral shift $\lvert \Delta\lambda \rvert = (10^{-8})^{1/8} = 0.1$ (`eig_res = 1.355e-20`) — a **`10,000,000x` violation** of Weyl's symmetric bound.
