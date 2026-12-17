# Sylow $p$-Subgroup Theorems ($S_4, A_5$) and the Alternating Group $A_4$ Boundary

## 1. Mathematical Overview

For a finite group $G$ of order $\lvert G \rvert = p^k m$ with $\gcd(p, m) = 1$, **Sylow's Theorems** guarantee the existence of Sylow $p$-subgroups of order $p^k$, prove that all Sylow $p$-subgroups are mutually conjugate, and constrain their count $n_p$ by $n_p \equiv 1 \pmod p$ and $n_p \mid m$.

## 2. Numerical Verification (`sylow_p_subgroup_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $S_4$ ($\lvert G \rvert = 24 = 2^3 \cdot 3$) | $n_2 = 3 \equiv 1 \pmod 2$, $n_3 = 4 \equiv 1 \pmod 3$, transitive conjugation | `s4_n2 = 3`, `s4_n3 = 4`, `conj_match = 1` | PASS |
| $A_5$ ($\lvert G \rvert = 60 = 2^2 \cdot 3 \cdot 5$) | $n_5 = 6$, $n_3 = 10$, element orders $1 + 15 + 20 + 24 = 60$ | `a5_ord = 60`, `a5_n5 = 6`, `a5_n3 = 10` | PASS |
| Converse of Lagrange in $A_4$ ($\lvert G \rvert = 12$) | $6 \mid 12$ yet zero subgroups of order $6$ across all $\binom{11}{5} = 462$ subsets | `wall_a4_checked = 462`, `wall_a4_ord6 = 0` | PASS |

## 3. Boundary Conditions and Counterexamples

While Sylow's theorem guarantees subgroups for every prime-power divisor $p^k \mid \lvert G \rvert$, the converse of Lagrange's theorem fails for composite divisors: exhaustive closure verification over all $462$ six-element subsets of $A_4$ containing the identity proves that $A_4$ has no subgroup of order $6$.

## 4. Formal Verification Summary

- **Mathlib4 (`SylowPSubgroupMathlib.lean`):** 14 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`SylowPSubgroupStandalone.lean`):** 14 machine-checked theorems (including verified SOS Gram certificates).
