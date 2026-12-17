# Abel's Limit Theorem, Hardy–Littlewood Tauberian Condition, and Grandi Series Boundary

## 1. Mathematical Overview

**Abel's Limit Theorem** proves that if a numerical series $\sum_{n=0}^\infty a_n = S$ converges, then its radial power series satisfies $\lim_{r \to 1^-} \sum_{n=0}^\infty a_n r^n = S$. The converse fails in general without a Tauberian side condition: **Tauber's / Littlewood's Theorem** restores convergence of $\sum a_n$ from existence of the Abel limit whenever $n \lvert a_n \rvert = O(1)$.

## 2. Numerical Verification (`hardy_tauberian_abel_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Alternating harmonic series $\sum_{n=1}^\infty (-1)^{n-1}/n = \ln 2$ | Tauberian $n \lvert a_n \rvert = 1$; Abel limit $\ln(1+r) \to \ln 2$; strict Leibniz bracketing | `abel_err = 1.11e-15`, `leib_viols = 0` | PASS |
| Grandi series $\sum_{n=0}^\infty (-1)^n$ ($n \lvert a_n \rvert = n \to \infty$) | Abel limit $\frac{1}{1+r} \to \frac{1}{2}$ while partial sums oscillate between $0$ and $1$ | `grandi_err = 3.11e-15`, `grandi_osc = 1` | PASS |

## 3. Boundary Conditions and Counterexamples

Without the $O(1/n)$ Tauberian decay condition, Abel summability does not imply ordinary convergence: for Grandi's series $a_n = (-1)^n$, the radial sum $f(r) = (1 + r)^{-1}$ converges smoothly to $1/2$ as $r \to 1^-$, yet the partial sums $s_N \in \lbrace 0, 1 \rbrace$ sustain permanent unit-amplitude oscillation.

## 4. Formal Verification Summary

- **Mathlib4 (`HardyTauberianAbelMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HardyTauberianAbelStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
