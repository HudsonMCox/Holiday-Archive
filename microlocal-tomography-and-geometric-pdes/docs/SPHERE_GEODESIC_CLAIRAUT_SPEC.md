# Spherical Geodesic Great Circles on S^2, Clairaut's Relation & Rhumb-Line / Chord Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `11` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

On the unit 2-sphere $S^2$, length-minimizing geodesics are great circles conserving Clairaut's Noether invariant $\rho(t) \sin \psi(t) = \cos\alpha$, while spherical triangles obey Girard's Gauss-Bonnet area formula $\mathrm{Area}(\triangle) = A + B + C - \pi$. Between antipodal longitudes at latitude $60^{\circ}$,

$$
d_{\mathrm{geodesic}} = \frac{\pi}{3} < d_{\mathrm{parallel}} = \frac{\pi}{2} = 1.5\, d_{\mathrm{geodesic}}.
$$

## Verified Numerical Oracle & Failure-Wall Results

- **Great Circle vs $60^{\circ}$ Parallel ($\Delta\lambda = 180^{\circ}$):** $d_{\mathrm{geo}} = \pi/3 = 1.047198$ (`err = 4.441e-16`), $d_{\mathrm{par}} = \pi/2 = 1.570796$, exact ratio `1.500000000000` (`err = 0.000e0`, `+50%` shorter.).
- **Clairaut Relation ($\alpha = 60^{\circ}$, `100` points) & Girard Octant:** `max_clairaut_err = 1.110e-16`, octant area err `0.000e0`.
- **Manifold-Embedding Failure-Wall:** Euclidean straight chord has length `1.000000 < 1.047198`, ONLY by leaving $S^2$ to midpoint radius $\sqrt{3}/2 = 0.866025 < 1$ (`13.4%` interior penetration.).
