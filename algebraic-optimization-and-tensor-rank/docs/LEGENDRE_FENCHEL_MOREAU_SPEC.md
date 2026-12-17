# Moreau Envelope, Proximal Operator, Moreau Decomposition & Non-Convex Duality Gap Wall

## Overview

This suite formally verifies the Moreau identity $\operatorname{prox}_{\lambda f}(x) + \lambda \operatorname{prox}_{f^{\ast}/\lambda}(x/\lambda) = x$, the exact Huber-Moreau envelope correspondence for $f(x) = \lvert x \rvert$, $C^1$ envelope smoothness, and firm non-expansiveness across $101 \times 101$ pairs (`0` violations), juxtaposed with the **non-convex double-well wall** $f(x) = (x^2 - 1)^2$ where $f(0) - f^{\ast\ast}(0) = 1.0 > 0$ and the proximal map jumps discontinuously by $\sqrt{2}$.

## Mathematical Formulation

For a proper closed convex function $f$ with Fenchel conjugate $f^{\ast}$ and parameter $\lambda > 0$:

$$
\operatorname{prox}_{\lambda f}(x) + \lambda \operatorname{prox}_{f^{\ast}/\lambda}\!\left(\frac{x}{\lambda}\right) = x,
\qquad
\nabla M_{\lambda f}(x) = \frac{x - \operatorname{prox}_{\lambda f}(x)}{\lambda}.
$$

1. **Exact Moreau Identity & Huber Smoothing ($\lambda = 2$)**: $\operatorname{prox}_{\lambda \lvert \cdot \rvert}$ (soft-thresholding) plus $\operatorname{proj}_{[-\lambda, \lambda]}$ equals $x$ to `0.000e0`, $M_{\lambda \lvert \cdot \rvert} = \operatorname{Huber}_\lambda$ to `0.000e0`, and firm non-expansiveness holds across all $10{,}201$ pairs (`0` violations).
2. **Honest Failure Wall (Non-Convex Double-Well $f(x) = (x^2 - 1)^2$)**: the convex biconjugate $f^{\ast\ast}(0) = 0$ creates an exact Fenchel duality gap $f(0) - f^{\ast\ast}(0) = 1.0$, and $(z^2 - 1)^2 + z^2 = \frac{3}{4} + (z^2 - \frac{1}{2})^2$ attains its minimum $\frac{3}{4}$ at two symmetric minimizers $z = \pm 1/\sqrt{2}$ (proximal jump $= \sqrt{2} = 1.414214$).

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Moreau decomposition & Huber max error | $0.000 \times 10^{0}$ | $< 10^{-15}$ | PASS |
| Firm non-expansiveness violations | $0 / 10{,}201$ | exact $0$ | PASS |
| Wall: double-well gap $f(0) - f^{\ast\ast}(0)$ | $1.000000000000$ | exact $1.0$ | WALL VERIFIED |
| Wall: multi-valued prox jump at $x = 0$ | $1.414213562373$ ($\sqrt{2}$) | exact $\sqrt{2}$ | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`LegendreFenchelMoreauEnvelopeMathlib.lean`)**: 16 theorems (Moreau decompositions, Huber $C^1$ match, complete-square lower bound $\ge 3/4$, derivative identities, and non-convex wall disproofs).
- **Standalone Zero-Mathlib (`LegendreFenchelMoreauEnvelopeStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Moreau proximal firm non-expansiveness, `8x8` Huber smooth envelope, `6x6` Fenchel biconjugate).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
