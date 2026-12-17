# Legendre Orthogonal Polynomials, Christoffel-Darboux vs Hilbert Monomial Conditioning Wall

## Overview

This specification documents the formally verified Holiday suite for **Legendre Orthogonal Polynomials, Christoffel-Darboux vs Hilbert Monomial Conditioning Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidayHilbertLegendreOrthogMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidayHilbertLegendreOrthogVerified.lean`).

## Live Holiday Campaign Summary

| Metric | Value |
| :--- | :--- |
| **Mode-1 SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **Mode-2 Zero-LLM Proved** | `12` |
| **Mode-2 Zero-LLM Disproved (Failure Walls)** | `0` |
| **OOD Boundary Generalization AUC** | `1.0000` |
| **OOD Best Classification Accuracy** | `1.0000` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

The Legendre polynomials $P_n$ on $[-1, 1]$ satisfy the exact $L^2$ orthogonality relation and Christoffel-Darboux summation identity:

$$
\int_{-1}^{1} P_m(x) P_n(x)\,dx = \frac{2}{2n + 1}\delta_{mn}, \qquad \sum_{k=0}^{n} \frac{2k + 1}{2} P_k(x) P_k(y) = \frac{n + 1}{2} \frac{P_{n+1}(x) P_n(y) - P_n(x) P_{n+1}(y)}{x - y}.
$$

Replacing the orthonormal Legendre basis with raw monomials $\lbrace 1, x, \dots, x^{n-1} \rbrace$ on $[0, 1]$ produces the Hilbert Gram matrix $H_{ij} = \frac{1}{i + j + 1}$, whose condition number explodes exponentially in $n$.

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Legendre $L^2$ Orthogonality ($P_0 \dots P_6$, `28` inner products):** `max_err = 2.012e-11`.
- **Christoffel-Darboux Identity ($n = 6$, `50` random pairs):** `max |LHS - RHS| = 1.332e-15`.
- **Honest Hilbert Monomial Failure-Wall ($H_8$):** $\kappa_{\infty}(H_8) = 3.387 \times 10^{10}$ vs orthonormal Legendre $\kappa = 1.0$ (`3.39e10x` worse!).
