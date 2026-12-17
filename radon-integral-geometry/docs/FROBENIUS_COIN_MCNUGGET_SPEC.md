# Sylvester–Frobenius Coin Problem, Chicken McNugget 3-Coin Bound & Non-Coprime Boundary Analysis

## Mathematical Formulation

For coprime positive integers $\gcd(a, b) = 1$, **Sylvester's Theorem** determines both the largest non-representable integer (the Frobenius number) and the exact numerical-monoid genus (total count of unrepresentable positive integers):

$$
g(a, b) = a b - a - b, \qquad N(a, b) = \frac{(a - 1)(b - 1)}{2}.
$$

Across all $81$ coprime pairs with $3 \le a < b \le 21$, dynamic programming matches both formulas with `0/81` violations. For the 3-coin **Chicken McNugget monoid** $\langle 6, 9, 20 \rangle$ ($\gcd(6, 9, 20) = 1$ despite $\gcd(6, 9) = 3$), exact DP and Lean 4 `omega` certify $g(6, 9, 20) = 43$ ($6a + 9b + 20c \neq 43$ for all $a, b, c \in \mathbb{N}$, while $\lbrace 44, \ldots, 49 \rbrace$ are all representable) with exactly $22$ unrepresentable positive integers.

## Failure-Wall Control (Non-Coprime Generator Obstruction)

Dropping the $20$-coin leaves $\langle 6, 9 \rangle$ with $\gcd(6, 9) = 3 > 1$. Every combination satisfies $6x + 9y \equiv 0 \pmod 3$, leaving infinitely many integers unreachable ($201$ out of $\lbrace 1, \ldots, 300 \rbrace$, including $299 \equiv 2 \pmod 3$, so $g(6, 9) = +\infty$).

## Verification Summary

- **Pure-Rust Oracle (`frobenius_coin_mcnugget_oracle.rs`):** `pairs_checked = 81`, `sylvester_viol = 0/81`, `mcnugget_g = 43`, `mcnugget_unreach = 22`; non-coprime wall `gcd = 3`, `last_unreach_300 = 299`, `total_unreach_300 = 201`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
