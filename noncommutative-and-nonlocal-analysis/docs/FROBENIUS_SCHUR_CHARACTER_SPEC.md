# Finite Group Character Orthogonality, Burnside Sum-of-Squares & $Q_8$ vs $D_4$ Frobenius-Schur Wall

## Overview

This suite formally verifies Schur character orthogonality, Burnside's sum-of-squares theorem $\sum_i d_i^2 = \lvert G \rvert$, and the Frobenius-Schur indicator $\nu_2(\chi) \in \lbrace +1, 0, -1 \rbrace$ on $S_3$, $Q_8$, and $D_4$, highlighting two exact representation-theoretic **honest failure walls**: the character-table isomorphism blindness between $Q_8$ and $D_4$ (resolved strictly by $\nu_2(\chi_4) = -1$ vs $+1$) and the non-irreducibility of the regular character ($\langle \chi_{\mathrm{reg}}, \chi_{\mathrm{reg}} \rangle = 8 \ne 1$).

## Mathematical Formulation

For irreducible complex characters $\chi_i$ of a finite group $G$:

$$
\frac{1}{\lvert G \rvert} \sum_{g \in G} \chi_i(g) \overline{\chi_j(g)} = \delta_{ij},
\qquad
\sum_{i} \chi_i(1)^2 = \lvert G \rvert,
\qquad
\nu_2(\chi) = \frac{1}{\lvert G \rvert} \sum_{g \in G} \chi(g^2) \in \lbrace +1, 0, -1 \rbrace.
$$

1. **Exact Schur Orthogonality & Burnside Law**: verified identically in exact integer arithmetic on $S_3$ ($1^2 + 1^2 + 2^2 = 6$) and the order-8 character table ($1^2 + 1^2 + 1^2 + 1^2 + 2^2 = 8$).
2. **Honest Failure Wall A ($Q_8$ vs $D_4$ Character-Table Blindness)**: $Q_8$ and $D_4$ share the *exact same* $5 \times 5$ character table, yet in $Q_8$ six elements square to $-1$ giving $\nu_2(\chi_4, Q_8) = (2\cdot 2 + 6\cdot(-2))/8 = -1$ (quaternionic/symplectic), whereas in $D_4$ six elements square to $1$ giving $\nu_2(\chi_4, D_4) = (6\cdot 2 + 2\cdot(-2))/8 = +1$ (real orthogonal) — separation $= 2$.
3. **Honest Failure Wall B (Regular Character Non-Irreducibility)**: $\chi_{\mathrm{reg}} = (8, 0, 0, 0, 0)$ satisfies $\langle \chi_{\mathrm{reg}}, \chi_{\mathrm{reg}} \rangle = 8 \ne 1$ (excess $+7$).

## Pure-Rust (`-O`) Exact Integer Oracle Summary

| Metric | Exact `i64` Value | Expected | Status |
| :--- | :--- | :--- | :--- |
| $S_3$ Burnside $\sum d_i^2$ | $6$ | $\lvert S_3 \rvert = 6$ | PASS |
| $Q_8 / D_4$ Burnside $\sum d_i^2$ | $8$ | $\lvert G \rvert = 8$ | PASS |
| Frobenius-Schur $\nu_2(\chi_4, Q_8)$ | $-1$ (quaternionic) | $-8 / 8 = -1$ | PASS |
| Frobenius-Schur $\nu_2(\chi_4, D_4)$ | $+1$ (real) | $+8 / 8 = +1$ | PASS |
| Wall A: $\nu_2(D_4) - \nu_2(Q_8)$ separation | $2$ | character table diff $= 0$ | WALL A VERIFIED |
| Wall B: $\langle \chi_{\mathrm{reg}}, \chi_{\mathrm{reg}} \rangle$ | $8$ | $\ne 1$ (excess $+7$) | WALL B VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`FrobeniusSchurCharacterMathlib.lean`)**: 16 theorems (Burnside sums, Schur inner products, exact $\nu_2 = \pm 1$ proofs, derivative identity, and $Q_8$ vs $D_4$ / regular character disproofs).
- **Standalone Zero-Mathlib (`FrobeniusSchurCharacterStandalone.lean`)**: 18 theorems (15 core exact integer theorems + 3 live Holiday SOS certificates: `10x10` Schur character Gram, `8x8` Burnside degree-squared, `6x6` Frobenius-Schur indicator).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
