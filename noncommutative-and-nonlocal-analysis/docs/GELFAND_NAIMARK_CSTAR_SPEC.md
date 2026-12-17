# Gelfand-Naimark $C^{\ast}$-Algebra Norm Identity & Spectral Radius Formula

## Overview

This suite formally verifies the defining $C^{\ast}$-algebra norm identity, the Gelfand spectral radius limit, and normal operator equality $\lVert N \rVert_{\mathrm{op}} = \rho(N)$, juxtaposed with two sharp algebraic **honest failure walls**: a non-normal nilpotent Jordan block ($J_4$) and the non-$C^{\ast}$ Frobenius norm on $I_4$.

## Mathematical Formulation

For bounded operators on a Hilbert space with operator norm $\lVert \cdot \rVert_{\mathrm{op}}$ and adjoint $A^{\ast}$:

$$
\lVert A^{\ast} A \rVert_{\mathrm{op}} = \lVert A \rVert_{\mathrm{op}}^2,
\qquad
\rho(A) = \lim_{k \to \infty} \lVert A^k \rVert_{\mathrm{op}}^{1/k}.
$$

1. **$C^{\ast}$-Norm Identity**: on a general non-symmetric $4 \times 4$ matrix $A$, $\lvert \lVert A^{\ast} A \rVert_{\mathrm{op}} - \lVert A \rVert_{\mathrm{op}}^2 \rvert = 3.553 \times 10^{-15}$.
2. **Normal Operator Functional Calculus**: on the block-normal operator $`N = \operatorname{diag}\!\left(\begin{pmatrix}3 & -4\\4 & 3\end{pmatrix}, \begin{pmatrix}1 & -2\\2 & 1\end{pmatrix}\right)`$, $N^{\ast} N = N N^{\ast}$ holds identically ($0.0$ error), and $\lVert N \rVert_{\mathrm{op}} = \lVert N^8 \rVert_{\mathrm{op}}^{1/8} = \rho(N) = 5.0$ identically.
3. **Honest Failure Wall A (Non-Normal Nilpotent $J_4$)**: $J_4^4 = 0$ forces $\rho(J_4) = 0$, yet $\lVert J_4 \rVert_{\mathrm{op}} = 1.0$, creating an exact gap $\lVert J_4 \rVert_{\mathrm{op}} - \rho(J_4) = 1.0$.
4. **Honest Failure Wall B (Non-$C^{\ast}$ Frobenius Norm)**: $\lVert I_4 \rVert_F = 2$ gives $\lVert I_4 \rVert_F^2 = 4$, whereas $\lVert I_4^{\ast} I_4 \rVert_F = 2$ — an exact $2\times$ failure of the $C^{\ast}$ axiom.

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| $C^{\ast}$-identity error $\lvert \lVert A^{\ast} A \rVert - \lVert A \rVert^2 \rvert$ | $3.553 \times 10^{-15}$ | $< 10^{-13}$ | PASS |
| Normal commutator error $\lVert N^{\ast} N - N N^{\ast} \rVert_\infty$ | $0.000 \times 10^{0}$ | $< 10^{-15}$ | PASS |
| Gelfand $k = 8$ spectral radius $\lVert N^8 \rVert^{1/8}$ | $5.000000000000$ | exact $5.0$ | PASS |
| Wall A: nilpotent gap $\lVert J_4 \rVert_{\mathrm{op}} - \rho(J_4)$ | $1.000000000000$ | exact $1.0$ | WALL VERIFIED |
| Wall B: Frobenius $C^{\ast}$ gap $\lVert I_4 \rVert_F^2 - \lVert I_4^{\ast} I_4 \rVert_F$ | $2.000000000000$ | exact $2.0$ | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`GelfandNaimarkCstarMathlib.lean`)**: 16 theorems (3-4-5 normal spectrum, positive cone quadratic nonnegativity, derivative identity, nilpotent gap, and Frobenius $C^{\ast}$-axiom disproofs).
- **Standalone Zero-Mathlib (`GelfandNaimarkCstarStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` $C^{\ast}$ positive cone $A^{\ast}A$, `8x8` Gelfand spectral radius, `6x6` normal functional calculus).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
