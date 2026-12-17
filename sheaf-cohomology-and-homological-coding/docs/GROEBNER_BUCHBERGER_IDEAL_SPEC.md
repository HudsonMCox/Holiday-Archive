# Buchberger's Algorithm and Gröbner Basis of the Twisted Cubic Ideal

## 1. Mathematical Overview

**Buchberger's Criterion** characterizes a Gröbner basis $G = \lbrace g_1, \dots, g_s \rbrace$ of a polynomial ideal $I \subset k[x_1, \dots, x_n]$ as a generating set whose pairwise $S$-polynomials $S(g_i, g_j)$ all reduce to $0$ modulo $G$. Under lexicographic order $x > y > z$, completing the twisted cubic ideal $I = \langle x^2 - y, x^3 - z \rangle$ yields the 4-element Gröbner basis $G = \lbrace x^2 - y, xy - z, xz - y^2, y^3 - z^2 \rbrace$.

## 2. Numerical Verification (`groebner_buchberger_ideal_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Buchberger's criterion on all $\binom{4}{2} = 6$ pairs | Every $S(g_i, g_j)$ reduces to $0$ modulo $G$; $x^3 - z \in \langle G \rangle$ | `gb_size = 4`, `s_pairs = 6`, `nonzero_s = 0` | PASS |
| Ideal membership of $f = y^3 - z^2 \in I$ modulo raw $\lbrace x^2 - y, x^3 - z \rbrace$ | Naive division leaves `f` completely unreduced (`2` non-zero terms) despite $f \in I$ | `raw_rem_terms = 2` | PASS |

## 3. Boundary Conditions and Counterexamples

Multivariate division by an arbitrary non-Gröbner generating set cannot decide ideal membership: the elimination polynomial $y^3 - z^2$ lies in $I = \langle x^2 - y, x^3 - z \rangle$, yet neither leading term ($x^2$ or $x^3$) divides $y^3$ or $z^2$, causing raw division to return a false-negative non-zero remainder.

## 4. Formal Verification Summary

- **Mathlib4 (`GroebnerBuchbergerIdealMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`GroebnerBuchbergerIdealStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
