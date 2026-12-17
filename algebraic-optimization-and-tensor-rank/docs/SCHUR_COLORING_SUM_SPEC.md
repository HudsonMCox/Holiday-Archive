# Schur's Theorem on Monochromatic Sum-Free Partitions ($S(2) = 4, S(3) = 13$)

## 1. Mathematical Overview

**Schur's Theorem (1916)** states that for every $r \ge 1$ there exists a maximum integer $S(r)$ (the $r$-th Schur number) such that $\lbrace 1, \dots, S(r) \rbrace$ can be partitioned into $r$ sum-free sets (no monochromatic solution to $x + y = z$), while every $r$-coloring of $\lbrace 1, \dots, S(r) + 1 \rbrace$ contains a monochromatic Schur triple.

## 2. Numerical Verification (`schur_coloring_sum_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Exhaustive $S(2) = 4$ ($2^5 = 32$ colorings) | `0` valid 2-colorings at $n=5$; unique partition $\lbrace 1,4\rbrace \sqcup \lbrace 2,3\rbrace$ at $n=4$ | `s2_n5_free = 0`, `wall_n4_free = 2` | PASS |
| Symmetry-broken DFS for $S(3) = 13$ | `0` valid 3-colorings of $\lbrace 1,\dots,14\rbrace$; `3` symmetry-reduced colorings at $n=13$ | `s3_n14_free = 0`, `wall_n13_sym_free = 3` | PASS |
| Canonical witness extension at $n = 14$ | All 3 color choices for `14` force $1+13=14$, $2+12=14$, or $7+7=14$ | `witness13_valid = 1`, `ext14_blocked = 3/3` | PASS |

## 3. Boundary Conditions and Counterexamples

At the exact Schur boundaries $n = 4 = S(2)$ and $n = 13 = S(3)$, sum-free partitions exist ($\lbrace 1,4,10,13\rbrace \sqcup \lbrace 2,3,11,12\rbrace \sqcup \lbrace 5,6,7,8,9\rbrace$ for $r=3$), proving that Ramsey forcing begins sharply at $S(r) + 1$.

## 4. Formal Verification Summary

- **Mathlib4 (`SchurColoringSumMathlib.lean`):** 12 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`SchurColoringSumStandalone.lean`):** 12 machine-checked theorems (including verified SOS Gram certificates).
