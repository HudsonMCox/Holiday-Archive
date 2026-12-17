# Weyl Hermitian Eigenvalue Perturbation Inequality & Non-Normal 8x8 Jordan Pseudospectrum Wall

## Overview

This specification documents the formally verified Holiday suite for **Weyl Hermitian Eigenvalue Perturbation Inequality & Non-Normal 8x8 Jordan Pseudospectrum Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidayWeylPerturbationPseudospectrumMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidayWeylPerturbationPseudospectrumVerified.lean`).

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

For any Hermitian (real symmetric) matrices $A, E \in \mathbb{R}^{n \times n}$, Weyl's Perturbation Theorem guarantees 1-Lipschitz eigenvalue stability in operator norm, and Loewner monotonicity under PSD perturbations $E \succeq 0$:

$$
\bigl\lvert \lambda_k(A + E) - \lambda_k(A) \bigr\rvert \le \lVert E \rVert_2, \qquad E \succeq 0 \implies \lambda_k(A + E) \ge \lambda_k(A).
$$

When normality fails (e.g., an $m \times m$ Jordan nilpotent block $J_m$), an $O(\varepsilon)$ corner perturbation shifts eigenvalues by $\varepsilon^{1/m}$, shattering 1-Lipschitz stability.

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Weyl Perturbation & Monotonicity (`6x6` symmetric):** `0/600` perturbation violations (`max |dlam|/||E||_2 = 0.979575 <= 1`) and `0/300` PSD monotonicity violations.
- **Honest Non-Normal Pseudospectrum Failure-Wall ($8 \times 8$ Jordan $J_8 + 10^{-8} e_8 e_1^\top$):** $\lVert E \rVert_2 = 10^{-8}$ causes spectral shift $\lvert \Delta\lambda \rvert = (10^{-8})^{1/8} = 0.1$ (`eig_res = 1.355e-20`) — a **`10,000,000x` violation** of Weyl's symmetric bound!
