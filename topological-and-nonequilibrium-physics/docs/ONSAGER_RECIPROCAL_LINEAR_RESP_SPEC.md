# Onsager Reciprocal Relations, Positive Entropy Production & Casimir-Hall / Second-Law Walls

## Overview

This suite formally verifies Onsager's reciprocal relations ($L_{12} = L_{21}$), strict positive entropy production ($\sigma = X^T L X > 0$ via Sylvester minors), and the Kelvin-Thomson thermoelectric relation $\Pi = T S$, juxtaposed with two sharp physical **honest failure walls**: the magnetic Casimir-Onsager skew-symmetric Hall term (nondissipative yet asymmetric by $+8$) and an over-coupled matrix ($\det L = -1 < 0$) that produces negative entropy $\sigma = -3 < 0$ in violation of the Second Law.

## Mathematical Formulation

For coupled linear irreversible fluxes $J = L X$ driven by thermodynamic affinities $X$:

$$
L = \begin{pmatrix} 5 & 2 \\ 2 & 3 \end{pmatrix},
\qquad
\det L = 11 > 0,
\qquad
5 \sigma(X) = (5 X_1 + 2 X_2)^2 + 11 X_2^2 \ge 0,
\qquad
\Pi = \frac{L_{21}}{L_{11}} = T \cdot \frac{L_{12}}{T L_{11}} = T S.
$$

1. **Positive Entropy Production & Kelvin-Thomson Identity**: $\min_{\lVert X \rVert = 1} \sigma(X) = 4 - \sqrt{5} = 1.763932 > 0$, with exact reciprocity error $0.0$ and Kelvin-Thomson error $5.551 \times 10^{-17}$.
2. **Honest Failure Wall A (Magnetic Casimir-Onsager Hall Skew Term)**: $`L_A = \begin{pmatrix} 0 & 4 \\ -4 & 0 \end{pmatrix}`$ breaks symmetry by $L_{12} - L_{21} = 8$ while generating strictly zero dissipation ($X^T L_A X \equiv 0$).
3. **Honest Failure Wall B (Second-Law Violation)**: increasing off-diagonal coupling to $`L_{\mathrm{bad}} = \begin{pmatrix} 5 & 4 \\ 4 & 3 \end{pmatrix}`$ flips $\det L_{\mathrm{bad}} = 15 - 16 = -1 < 0$, yielding $\sigma(3, -4) = -3 < 0$ (forbidden entropy destruction).

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Onsager reciprocity error $\lvert L_{12} - L_{21} \rvert$ | $0.000 \times 10^{0}$ | exact $0$ | PASS |
| Unit-sphere min entropy production $\sigma_{\min}$ | $1.763932438482$ | $4 - \sqrt{5}$ (err $4.16 \times 10^{-7}$) | PASS |
| Kelvin-Thomson $\lvert \Pi - T S \rvert$ | $5.551 \times 10^{-17}$ | $< 10^{-15}$ | PASS |
| Wall A: Hall asymmetry & max dissipation | gap $= 8.0$, diss $= 0.0$ | skew nondissipative | WALL A VERIFIED |
| Wall B: $L_{\mathrm{bad}}$ entropy at $(3, -4)$ | $\sigma = -3.0 < 0$ | $\det = -1$ (2nd Law broken) | WALL B VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`OnsagerReciprocalLinearRespMathlib.lean`)**: 16 theorems (complete-square entropy positivity, eigenvalue polynomial, Kelvin-Thomson identity, derivative identity, and Hall / Second-Law disproofs).
- **Standalone Zero-Mathlib (`OnsagerReciprocalLinearRespStandalone.lean`)**: 18 theorems (15 core exact integer theorems + 3 live Holiday SOS certificates: `10x10` Onsager entropy production, `8x8` Kelvin-Thomson reciprocity, `6x6` Sylvester Second-Law cone).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
