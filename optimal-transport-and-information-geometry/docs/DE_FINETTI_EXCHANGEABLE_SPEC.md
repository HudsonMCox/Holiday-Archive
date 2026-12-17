# de Finetti's Representation Theorem and Finite Exchangeability Boundary

## 1. Mathematical Overview

**de Finetti's Representation Theorem (1931)** proves that an infinite exchangeable sequence of binary random variables $(X_1, X_2, \dots)$ is uniquely represented as a conditionally i.i.d. Bernoulli mixture $P(X_1=x_1,\dots,X_n=x_n) = \int_0^1 \theta^{\sum x_i}(1-\theta)^{n-\sum x_i}\,d\mu(\theta)$. In particular, any such mixture enforces non-negative pairwise covariance $\operatorname{Cov}(X_1, X_2) = \operatorname{Var}(\Theta) \ge 0$.

## 2. Numerical Verification (`de_finetti_exchangeable_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Beta–Binomial $\mathrm{Beta}(2,3)$ across all $2^6 = 64$ tuples | Exact permutation symmetry; $\operatorname{Cov}(X_1, X_2) = \operatorname{Var}(\Theta) = 1/25 = 0.04$ | `sum_err = 1.33e-15`, `sym_err = 0.000e0`, `cov_err = 1.04e-16` | PASS |
| Integral mixture identity ($n=6, k=3$) | $\int_0^1 t^3(1-t)^3 \cdot 12t(1-t)^2\,dt = B(5,6)/B(2,3)$ | `mix_err = 1.21e-17` | PASS |
| Finite non-extendable urn ($2$ red, $2$ black, without replacement) | Exchangeable on $n=4$ yet $\operatorname{Cov}(X_1, X_2) = -1/12 < 0$ | `wall_cov = -0.083333`, `wall_cov_err = 1.39e-17` | PASS |

## 3. Boundary Conditions and Counterexamples

Finite exchangeability does not suffice for a de Finetti mixture representation: drawing without replacement from a balanced $N$-ball urn yields exact negative covariance $\operatorname{Cov}(X_1, X_2) = -\frac{1}{4(N-1)} < 0$ ($-1/12$ at $N=4$), violating the non-negative covariance requirement of every infinite i.i.d. mixture.

## 4. Formal Verification Summary

- **Mathlib4 (`DeFinettiExchangeableMathlib.lean`):** 11 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`DeFinettiExchangeableStandalone.lean`):** 11 machine-checked theorems (including verified SOS Gram certificates).
