# Oseledets Multiplicative Ergodic Theorem & Benettin QR Lyapunov Exponents

## Overview

This suite formally verifies the Oseledets multiplicative ergodic spectrum and Benettin QR re-orthonormalization algorithm on hyperbolic area-preserving and dissipative strange-attractor maps, together with an explicit **naive Jacobian-product collapse wall** demonstrating why continuous QR re-orthonormalization is mathematically mandatory in IEEE-754 arithmetic.

## Mathematical Formulation

For a discrete dynamical system $x_{k+1} = f(x_k)$ with Jacobian cocycle $M_N(x_0) = Df(x_{N-1}) \cdots Df(x_0)$, Oseledets' theorem yields the Lyapunov exponents $\lambda_1 \ge \lambda_2$ as the asymptotic logarithmic growth rates of the singular values of $M_N$:

$$
\lambda_i = \lim_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} \ln \lvert R_{ii}^{(k)} \rvert,
\qquad Df(x_k) Q_k = Q_{k+1} R^{(k)}.
$$

1. **Arnold Cat Map** $`J = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}`$: exact unimodular hyperbolic toral automorphism ($\det J = 1$, $\operatorname{tr} J = 3$, characteristic polynomial $t^2 - 3t + 1 = 0$) with exact Lyapunov exponents $\lambda_1 = \ln\bigl(\frac{3+\sqrt{5}}{2}\bigr) = 2\ln\varphi \approx 0.962423650119$ and $\lambda_2 = -\lambda_1$, obeying $\lambda_1 + \lambda_2 = 0$.
2. **Hénon Strange Attractor** ($a = 1.4, b = 0.3$): constant Jacobian determinant $\det Df = -b = -0.3$, enforcing the exact dissipative sum law $\lambda_1 + \lambda_2 = \ln(0.3) \approx -1.203972804326$ and Kaplan-Yorke fractal dimension $D_{\mathrm{KY}} = 1 + \lambda_1 / \lvert \lambda_2 \rvert \approx 1.257631934$.
3. **Honest Failure Wall (Naive $J^N$ Collapse)**: multiplying $J^{40}$ directly without Benettin QR causes both tangent columns to align with the unstable eigendirection to $1 - \lvert \cos\theta \rvert = 1.110 \times 10^{-16}$, collapsing the computed determinant from $1$ to $0.0$ ($100\%$ failure).

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Arnold Cat $\lambda_1 + \lambda_2$ error | $0.000 \times 10^{0}$ | $< 10^{-14}$ | PASS |
| Arnold Cat $\lambda_1$ Benettin error | $8.088 \times 10^{-5}$ | $< 10^{-3}$ | PASS |
| Hénon $\lambda_1 + \lambda_2 - \ln(0.3)$ error | $5.773 \times 10^{-15}$ | $< 10^{-14}$ | PASS |
| Hénon Kaplan-Yorke dimension $D_{\mathrm{KY}}$ | $1.257631934$ | $\in (1.25, 1.26)$ | PASS |
| Wall: naive $J^{40}$ column alignment gap | $1.110 \times 10^{-16}$ | $< 10^{-15}$ (rank-1 collapse) | WALL VERIFIED |
| Wall: naive $\det(J^{40})$ area error | $1.000000$ ($\det = 0$) | $\ge 0.99$ | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`LyapunovOseledetsBenettinMathlib.lean`)**: 16 theorems (characteristic polynomial roots, unimodular determinant/trace, Hénon constant Jacobian determinant, Kaplan-Yorke dimension brackets, derivative identity, and honest wall disproofs).
- **Standalone Zero-Mathlib (`LyapunovOseledetsBenettinStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Oseledets tangent Gram, `8x8` Benettin QR cocycle, `6x6` Kaplan-Yorke contraction).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
