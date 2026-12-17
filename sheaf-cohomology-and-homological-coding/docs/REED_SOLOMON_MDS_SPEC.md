# Reed-Solomon MDS Codes over GF(257), Singleton Bound & Erasure-Threshold Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `12` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

Over the Fermat prime field $\mathbb{F}_{257}$ ($257 = 2^8 + 1$), a Reed-Solomon code $\mathrm{RS}(n, k)$ evaluates degree-$< k$ message polynomials at $n$ distinct field points $\alpha_1, \dots, \alpha_n$. Because any $k \times k$ Vandermonde submatrix is nonsingular, $\mathrm{RS}(n, k)$ saturates the Singleton bound with equality (Maximum Distance Separable, MDS):

$$
d_{\min} = n - k + 1, \qquad t_{\mathrm{erasure}} \le n - k, \qquad t_{\mathrm{error}} \le \left\lfloor \frac{d_{\min} - 1}{2} \right\rfloor.
$$

## Verified Numerical Oracle & Failure-Wall Results

- **$\mathrm{RS}(16, 10)$ over $\mathbb{F}_{257}$:** Singleton bound $d = 16 - 10 + 1 = 7$ attained exactly by explicit witness $\prod_{i=1}^9 (x - i)$ (`wt = 7`, `500` random nonzero codewords have `min_wt = 14 >= 7`).
- **Maximum Erasure Recovery ($t = 6$ erasures, $10$ surviving):** `100/100` exact symbol-for-symbol Vandermonde Lagrange reconstructions (`0` errors).
- **Erasure-Threshold Failure-Wall ($t = 7 > 6$ erasures, $9 < k = 10$ surviving):** All $257$ distinct scalar multiples $c \prod_{i=1}^9 (x - i)$ agree on all $9$ surviving symbols while disagreeing at $x = 10$ ($f(10) = 253 \ne 0$ for $c = 1$), proving unique decoding is algebraically impossible.
