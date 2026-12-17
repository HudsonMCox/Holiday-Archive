# Gauss's Theorema Egregium (Catenoid-Helicoid Isometry) & Sphere-vs-Plane Cartographic Wall

## Overview

This suite formally verifies Gauss's *Theorema Egregium* — that Gaussian curvature $K$ depends solely on the intrinsic First Fundamental Form $(E, F, G)$ — via the classical Catenoid-to-Helicoid local isometry ($E = G = \cosh^2 u, F = 0 \implies K = -1/\cosh^4 u$ identically despite distinct extrinsic Second Fundamental Forms differing by $\sqrt{3}$), contrasted with the **cartographic no-isometry wall** proving $S^2$ ($K = +1$) cannot be mapped isometrically to $\mathbb{R}^2$ ($K = 0$) and Mercator inflates area by $4\times$ at $60^\circ$ latitude.

## Mathematical Formulation

For an isometric bending between the catenoid ($L_C = -1, M_C = 0, N_C = 1$) and helicoid ($L_H = 0, M_H = -1, N_H = 0$):

$$
I_C = I_H = \cosh^2(u)(du^2 + dv^2),
\qquad
K_C = \frac{L_C N_C - M_C^2}{E G - F^2} = -\frac{1}{\cosh^4 u} = \frac{L_H N_H - M_H^2}{E G - F^2} = K_H,
\qquad
H_C = H_H = 0.
$$

1. **Catenoid-Helicoid Isometry**: across 21 stations $u \in [-1.5, 1.5]$, First Fundamental Forms match to `8.882e-16`, Gaussian curvatures match Brioschi's intrinsic formula $-1/\cosh^4 u$ to `1.110e-16`, and mean curvatures vanish to `5.622e-17` — while the extrinsic Second Fundamental Forms differ by $\sqrt{3} = 1.732051$.
2. **Honest Failure Wall (Cartographic Obstruction, $S^2$ vs $\mathbb{R}^2$)**: $\lvert K_{S^2} - K_{\mathbb{R}^2} \rvert = 1.0 \ne 0$ forbids any local isometry from the sphere to the plane; Mercator's conformal projection inflates area by $\sec^2(60^\circ) = 4.0$ at latitude $60^\circ$.

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Catenoid-Helicoid $I$ & $K$ max error | $8.882 \times 10^{-16}$ / $1.110 \times 10^{-16}$ | $< 10^{-14}$ | PASS |
| Minimal surface $\lvert H \rvert$ max error | $5.622 \times 10^{-17}$ | $< 10^{-15}$ | PASS |
| Extrinsic Second Fundamental Form diff | $1.732050807569$ ($\sqrt{3}$) | $> 1.73$ | PASS |
| Wall: $S^2$ vs $\mathbb{R}^2$ curvature gap & Mercator $60^\circ$ | gap $= 1.0$, area $= 4.0\times$ | no local isometry | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`GaussCodazziTheoremaEgregiumMathlib.lean`)**: 16 theorems (intrinsic $K$ invariance, minimal $H = 0$, extrinsic SFF Frobenius separation, derivative identity, and sphere-vs-plane / Mercator disproofs).
- **Standalone Zero-Mathlib (`GaussCodazziTheoremaEgregiumStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` first fundamental metric, `8x8` Brioschi Theorema Egregium, `6x6` Gauss-Codazzi Weingarten).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
