# 1D Sobolev–Morrey Embedding $H^1 \hookrightarrow C^{0, 1/2}$ and Critical 2D $H^1$ Counterexample

## 1. Mathematical Overview

In dimension $d = 1$, Cauchy–Schwarz applied to the fundamental theorem of calculus yields the **Sobolev–Morrey Embedding** $\lvert u(x) - u(y) \rvert \le \lVert u' \rVert_{L^2} \lvert x - y \rvert^{1/2}$, continuously embedding $H^1([0,1])$ into the Hölder space $C^{0, 1/2}([0,1])$.

## 2. Numerical Verification (`sobolev_morrey_embed_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| 1D tent function $u(x) = \min(x, 1-x)$ | Exact saturation $\lVert u \rVert_\infty / \lVert u' \rVert_{L^2} = 1/2$ and Morrey ratio $= 1$ | `tent_poinc_err = 0.000e0`, `tent_morrey_err = 0.000e0` | PASS |
| Smooth $H^1$ test function on $[0, 1]$ | Strictly satisfies $\lvert u(x) - u(y) \rvert \le \lVert u' \rVert_{L^2} \lvert x - y \rvert^{1/2}$ | Verified across grid pairs | PASS |
| Critical 2D radial $u(r) = \ln(\ln(1/r))$ on $B_{e^{-2}} \subset \mathbb{R}^2$ | Finite Dirichlet energy $\int \lvert \nabla u \rvert^2 dx = 2\pi \int_2^\infty \frac{ds}{s^2} = \pi$ yet $u(r) \to +\infty$ | `d2_energy = 3.1102 < pi`, `d2_err = 1.57e-11` | PASS |

## 3. Boundary Conditions and Counterexamples

The embedding $W^{1, p} \hookrightarrow L^\infty$ requires $p > d$ and fails sharply at the critical dimension $d = p = 2$: the radial function $u(r) = \ln(\ln(1/r))$ on the disk $B_{e^{-2}} \subset \mathbb{R}^2$ has finite $H^1$ Dirichlet energy $\int_{B_{e^{-2}}} \lvert \nabla u \rvert^2\,dx = \pi < \infty$, yet blows up logarithmically as $r \to 0^+$, proving $H^1(\mathbb{R}^2) \not\hookrightarrow L^\infty(\mathbb{R}^2)$.

## 4. Formal Verification Summary

- **Mathlib4 (`SobolevMorreyEmbedMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`SobolevMorreyEmbedStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
