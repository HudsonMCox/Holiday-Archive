# Gauss-Bonnet Total Curvature on Ellipsoids, Torus Zero-Curvature & Hyperbolic Saddle Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `11` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

The Gauss-Bonnet theorem ties the local Riemannian Gaussian curvature $K$ of a closed orientable 2-manifold $M$ to its global topological Euler characteristic $\chi(M)$:

$$
\iint_{M} K\,dA = 2\pi \chi(M) = \begin{cases} 4\pi & M \cong S^2, \\ 0 & M \cong T^2. \end{cases}
$$

## Verified Numerical Oracle & Failure-Wall Results

- **Four Ellipsoids (`Sphere`, `Prolate`, `Oblate`, `Triaxial(1, 1.5, 2.5)`):** All four satisfy $\iint K\,dA = 4\pi$ (`max_err = 5.512e-9`) despite a `39.06x` local curvature spread on the triaxial ellipsoid.
- **Smooth 2-Torus ($R = 3, r = 1$):** $K_{\mathrm{outer}} = +0.25 > 0$ and $K_{\mathrm{inner}} = -0.50 < 0$ cancel identically to `1.749e-15` ($\chi = 0$).
- **Hyperbolic Saddle Failure-Wall ($z = x^2 - y^2$, `441` points):** $K(x, y) = -4 / (1 + 4x^2 + 4y^2)^2 \le -0.003673 < 0$ everywhere ($K(0, 0) = -4$).
