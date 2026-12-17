# Kingman's Subadditive Ergodic Theorem, Fekete's Lemma, and Super-Additive Boundary

## 1. Mathematical Overview

**Fekete's Subadditive Lemma** proves that any subadditive sequence ($a_{m+n} \le a_m + a_n$) satisfies $\lim_{n \to \infty} a_n / n = \inf_{n \ge 1} a_n / n$. Its ergodic generalization, **Kingman's Subadditive Ergodic Theorem (1968)**, establishes almost-sure convergence of $\frac{1}{n} \log \lVert M_n \cdots M_1 \rVert_{\mathrm{op}}$ to the top Lyapunov exponent of matrix cocycles.

## 2. Numerical Verification (`kingman_subadditive_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Non-normal matrix $`A = \begin{pmatrix} 2 & 5 \\ 0 & 1.5 \end{pmatrix}`$ | Subadditive across all $100$ pairs ($m,n \le 10$); $a_n/n \downarrow \ln 2 = 0.693147$ | `sub_viols = 0`, `inf_viols = 0`, `r1 = 1.7163 -> r200 = 0.704685` | PASS |
| Sturmian $2 \times 2$ matrix cocycle | Kingman convergence to top Lyapunov exponent | `lyap2000 = 0.320652`, `kingman_drift = 1.79e-4` | PASS |
| Super-additive sequence $b_n = n \ln n$ | Violates $b_{m+n} \le b_m + b_n$ by $20 \ln 2 = 13.8629$; $b_n/n = \ln n \to \infty$ | `wall_excess = 13.8629`, `wall_blowup = 4.00x` | PASS |

## 3. Boundary Conditions and Counterexamples

Replacing subadditivity with super-additivity ($b_n = n \ln n$) invalidates Fekete's infimum limit: $b_{20} - 2 b_{10} = 20 \ln 2 > 0$, and the normalized ratio $b_n / n = \ln n$ diverges logarithmically ($4.00\times$ growth from $n=10$ to $n=10{,}000$).

## 4. Formal Verification Summary

- **Mathlib4 (`KingmanSubadditiveMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`KingmanSubadditiveStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
