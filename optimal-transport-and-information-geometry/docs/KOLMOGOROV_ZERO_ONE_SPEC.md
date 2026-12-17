# Kolmogorov's 0–1 Law and Dependent Pólya Urn Tail Counterexample

## 1. Mathematical Overview

**Kolmogorov's 0–1 Law (1933)** proves that for any sequence of independent random variables $(X_1, X_2, \dots)$, every event $A$ in the tail $\sigma$-algebra $\mathcal{T} = \bigcap_{n=1}^\infty \sigma(X_n, X_{n+1}, \dots)$ is independent of itself, forcing $P(A) = P(A)^2$ and therefore $P(A) \in \lbrace 0, 1 \rbrace$.

## 2. Numerical Verification (`kolmogorov_zero_one_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Independent Bernoulli($0.6$) prefix-vs-suffix factorization ($2^{10} = 1024$ paths) | Exact product factorization $P(E_{\mathrm{pre}} \cap E_{\mathrm{suf}}) = P(E_{\mathrm{pre}}) P(E_{\mathrm{suf}})$ | `indep_err = 0.000e0` | PASS |
| Reinforced Pólya urn ($r_0 = 2, b_0 = 3$) | Limiting red fraction $\Theta \sim \mathrm{Beta}(2, 3)$; tail event $P(\Theta \le 1/2) = 11/16 = 0.6875$ | `polya_p = 0.6875`, `polya_err = 2.22e-16` | PASS |
| Non-degenerate tail gap | $P(\Theta \le 1/2) \notin \lbrace 0, 1 \rbrace$ with $\min(p, 1-p) = 5/16 = 0.3125$ | `non_01_gap = 0.3125` | PASS |

## 3. Boundary Conditions and Counterexamples

Independence of the coordinate variables cannot be dropped: in a reinforced Pólya urn starting with $2$ red and $3$ black balls, the asymptotic proportion $\Theta = \lim_{n \to \infty} \frac{1}{n} \sum_{k=1}^n X_k$ is $\mathcal{T}$-measurable yet follows a non-degenerate $\mathrm{Beta}(2, 3)$ distribution, yielding the exact intermediate tail probability $P(\Theta \le 1/2) = 11/16 \notin \lbrace 0, 1 \rbrace$.

## 4. Formal Verification Summary

- **Mathlib4 (`KolmogorovZeroOneMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`KolmogorovZeroOneStandalone.lean`):** 11 machine-checked theorems (including verified SOS Gram certificates).
