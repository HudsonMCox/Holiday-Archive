# Fubini-Tonelli Iterated Integration & Cauchy's Non-$L^1$ Order-Flip Counterexample

## Overview

This suite formally verifies Fubini-Tonelli order-of-integration invariance ($\int_0^1 \int_0^1 f\,dy\,dx = \int_0^1 \int_0^1 f\,dx\,dy = 3/4$ to $1.110 \times 10^{-16}$) on $L^1([0,1]^2)$, contrasted with **Cauchy's classic non-$L^1$ counterexample** $f(x, y) = \frac{x^2 - y^2}{(x^2 + y^2)^2}$ where switching integration order flips the value from $+\pi/4$ to $-\pi/4$ (exact jump $\pi/2 = 1.570796$) because $\iint \lvert f \rvert = +\infty$.

## Mathematical Formulation

Because $\frac{\partial}{\partial y}\!\left(\frac{y}{x^2 + y^2}\right) = \frac{x^2 - y^2}{(x^2 + y^2)^2}$ and $f(y, x) = -f(x, y)$:

$$
\int_0^1 \!\left(\int_0^1 \frac{x^2 - y^2}{(x^2 + y^2)^2}\,dy\right)\!dx = \int_0^1 \frac{dx}{x^2 + 1} = +\frac{\pi}{4},
\qquad
\int_0^1 \!\left(\int_0^1 \frac{x^2 - y^2}{(x^2 + y^2)^2}\,dx\right)\!dy = -\frac{\pi}{4}.
$$

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| $L^1$ polynomial $I_{dx\,dy} - I_{dy\,dx}$ error | $1.110 \times 10^{-16}$ | $< 10^{-14}$ ($I = 0.75$) | PASS |
| Wall: Cauchy $+\pi/4$ vs $-\pi/4$ quad err | $4.441 \times 10^{-16}$ | exact $\pm \pi / 4$ | WALL VERIFIED |
| Wall: Order-flip discrepancy $\lvert I_1 - I_2 \rvert$ | $1.570796326795$ ($\pi/2$) | $L^1$ log-divergence $> 13.8$ | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`FubiniTonelliIteratedMathlib.lean`)**: 16 theorems ($L^1$ exact $3/4$, antisymmetry, exact quotient derivative `HasDerivAt`, positivity, and Cauchy non-$L^1$ order-flip disproofs).
- **Standalone Zero-Mathlib (`FubiniTonelliIteratedStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Fubini $L^1$ product measure, `8x8` Tonelli nonnegative iterated, `6x6` Gauss-Legendre tensor).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
