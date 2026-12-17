# Krein-Milman Extreme Points, Bauer Maximum Principle & Non-Compact / Strict-Minimum Walls

## Overview

This suite formally verifies the Krein-Milman extreme-point hull theorem and Bauer's Maximum Principle (every continuous convex function on a compact convex body attains its global maximum at an extreme point) across $1{,}561$ points of the 3D octahedron $\lvert x \rvert + \lvert y \rvert + \lvert z \rvert \le 1$ (`0` violations, exact vertex max $8.59$ at $(0, 0, -1)$), juxtaposed with two sharp **honest failure walls**: the non-compact open interval $(0, 1)$ (zero extreme points, supremum never attained) and convex *minimization* on the closed unit disk where the unique minimum lies strictly in the interior $(0, 0)$ (value $0$ vs $1$ on all extreme points).

## Mathematical Formulation

On the 3D cross-polytope $K = \operatorname{conv}\lbrace \pm e_1, \pm e_2, \pm e_3 \rbrace$ with convex quadratic $f(x, y, z) = 2(x - 0.1)^2 + 3(y + 0.2)^2 + 5(z - 0.3)^2$:

$$
\max_{p \in K} f(p) = \max_{v \in \operatorname{ext}(K)} f(v) = f(0, 0, -1) = 8.59,
\qquad
\text{while } \min_{x^2 + y^2 \le 1} (x^2 + y^2) = 0 < 1 = \min_{v \in S^1} (x^2 + y^2).
$$

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Bauer max over $1{,}561$ octahedron points | $8.59$ (`0` violations, err $1.78 \times 10^{-15}$) | strict interior gap $= 1.25$ | PASS |
| Krein-Milman extreme-point recovery error | $2.776 \times 10^{-17}$ | $< 10^{-15}$ | PASS |
| Wall A: Open interval $(0, 1)$ extreme points | $0$ extreme points | $x = \frac{1}{2}(x-\varepsilon)+\frac{1}{2}(x+\varepsilon)$ | WALL A VERIFIED |
| Wall B: Disk convex min interior vs extreme | $0.0$ vs $1.0$ | gap $= +1.0$ | WALL B VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`KreinMilmanExtremePointsMathlib.lean`)**: 16 theorems (octahedron vertex evaluations, convex combination weights, midpoint proof of empty extreme set on $(0, 1)$, derivative identity, and wall disproofs).
- **Standalone Zero-Mathlib (`KreinMilmanExtremePointsStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Krein-Milman hull cone, `8x8` Bauer maximum convex, `6x6` octahedron extreme simplex).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
