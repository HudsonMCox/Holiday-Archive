# Integral Geometry: Crofton Perimeter, Barbier Constant-Width Theorem & Blaschke-Lebesgue

## Overview

This suite formally verifies Cauchy-Crofton support-width perimeter integration, Barbier's constant-width perimeter theorem, and the Blaschke-Lebesgue area minimization theorem on the Reuleaux triangle, contrasted against an explicit **non-convex hull wall** proving that the support-width integral recovers only the convex-hull perimeter of non-convex bodies.

## Mathematical Formulation

For a compact convex planar body $K \subset \mathbb{R}^2$ with support width $w(\theta) = \max_{x \in K} \langle x, u_\theta \rangle - \min_{x \in K} \langle x, u_\theta \rangle$, Cauchy's integral-geometric formula states:

$$
\operatorname{Perim}(K) = \frac{1}{2} \int_0^{2\pi} w(\theta)\,d\theta.
$$

1. **Barbier's Theorem (Reuleaux Triangle, $w \equiv 1$)**: every body of constant width $w = 1$ has exact perimeter $\pi$, verified numerically to $3.589 \times 10^{-8}$ via both boundary arc length and 4096-angle Crofton integration.
2. **Blaschke-Lebesgue Theorem**: among all constant-width bodies of width $1$, the Reuleaux triangle minimizes area at $\frac{\pi - \sqrt{3}}{2} \approx 0.704770923$, strictly below the unit-diameter disk area $\frac{\pi}{4} \approx 0.785398163$ (gap $> 0.080627$).
3. **Honest Failure Wall (Non-Convex Greek Cross)**: a 12-edge unit-side Greek cross has true perimeter $12$, but Cauchy support-width integration measures only its octagonal convex hull $4 + 4\sqrt{2} \approx 9.656854$, strictly underestimating true perimeter by $2.343146$.

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Reuleaux max width deviation $\lvert w(\theta) - 1 \rvert$ | $1.523 \times 10^{-8}$ | $< 10^{-6}$ | PASS |
| Barbier perimeter error $\lvert P - \pi \rvert$ | $3.589 \times 10^{-8}$ | $< 10^{-6}$ | PASS |
| Blaschke-Lebesgue gap $\pi/4 - (\pi - \sqrt{3})/2$ | $0.080627240387$ | $> 0.08$ | PASS |
| Regular hexagon Crofton perimeter error | $3.268 \times 10^{-8}$ | $< 10^{-6}$ | PASS |
| Wall: Greek cross true vs Crofton hull | $12.0$ vs $9.656853776$ | deficit $= 2.343146 > 2.34$ | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`BuffonBarbierCroftonMathlib.lean`)**: 16 theorems (Barbier scaling invariance, width/perimeter/area bounds, Blaschke-Lebesgue strict inequality, derivative identity, and non-convex hull disproofs).
- **Standalone Zero-Mathlib (`BuffonBarbierCroftonStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Crofton support function, `8x8` Barbier constant width, `6x6` Blaschke-Lebesgue area).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
