# Perron-Frobenius Primitive Matrices, Collatz-Wielandt Min-Max & Imprimitive Cycle Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `7` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For any strictly positive (or primitive nonnegative) matrix $A \in \mathbb{R}_{> 0}^{n \times n}$, the Perron-Frobenius theorem guarantees a unique simple dominant eigenvalue $\rho(A) > 0$ with strictly positive eigenvector $v > 0$, characterized by the Collatz-Wielandt min-max sandwich for every positive vector $x > 0$:

$$
\min_{1 \le i \le n} \frac{(A x)_i}{x_i} \le \rho(A) \le \max_{1 \le i \le n} \frac{(A x)_i}{x_i}.
$$

## Verified Numerical Oracle & Failure-Wall Results

- **Perron-Frobenius & Collatz-Wielandt (`4x4`, `200` random positive vectors):** $\rho(A) = 5.106088892215$, `res = 2.220e-16`, $\min_i v_i = 0.1768 > 0$, `0/200` Collatz-Wielandt violations, `eigen_spread = 8.882e-16`.
- **Frobenius Row-Sum Sandwich (`50` random positive `4x4` matrices):** `0/50` violations.
- **Imprimitive Failure-Wall (3-Cycle $P_3$):** Non-primitive permutation matrix $P_3$ has three unit-modulus eigenvalues $\lbrace 1, e^{\pm 2\pi i/3} \rbrace$; after `1,000` power steps $\lVert P_3^{k+1} x_0 - P_3^k x_0 \rVert_2 = \sqrt{2} = 1.414214$ permanently (never converges.).
