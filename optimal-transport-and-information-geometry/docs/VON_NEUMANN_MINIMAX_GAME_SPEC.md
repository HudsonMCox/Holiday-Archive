# von Neumann Minimax Theorem, Zero-Sum Mixed Nash Equilibrium & Pure-Strategy Wall

## Overview

This suite formally verifies von Neumann's Minimax Theorem on the asymmetric $2 \times 2$ zero-sum game $`A = \begin{pmatrix} 3 & -1 \\ -2 & 4 \end{pmatrix}`$, certifying zero mixed duality gap at the exact mixed Nash equilibrium $p^{\ast} = (3/5, 2/5)$, $q^{\ast} = (1/2, 1/2)$, $v^{\ast} = 1.0$ (`2.220e-16` error), contrasted with the **pure-strategy non-existence wall** where $\max_i \min_j A_{ij} = -1 < 3 = \min_j \max_i A_{ij}$ (exact duality gap $= +4.0$).

## Mathematical Formulation

The bilinear payoff factors cleanly around the mixed saddle $(p^{\ast}, q^{\ast}) = (3/5, 1/2)$:

$$
p^T A q - 1 = 10\!\left(p - \frac{3}{5}\right)\!\left(q - \frac{1}{2}\right),
\qquad
\max_p \min_q p^T A q = 1 = \min_q \max_p p^T A q,
\qquad
\text{vs. pure gap } 3 - (-1) = 4.
$$

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Mixed minimax duality gap & saddle error | $2.220 \times 10^{-16}$ | exact $v^{\ast} = 1.0$ | PASS |
| Wall: pure $\max_i \min_j$ vs $\min_j \max_i$ | $-1.0$ vs $+3.0$ | exact gap $= +4.0$ | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`VonNeumannMinimaxGameMathlib.lean`)**: 16 theorems (exact bilinear saddle factorization, indifference equations, simplex bounds, derivative identity, and pure-strategy gap disproofs).
- **Standalone Zero-Mathlib (`VonNeumannMinimaxGameStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` von Neumann minimax saddle, `8x8` zero-sum Nash simplex, `6x6` bilinear payoff duality).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
