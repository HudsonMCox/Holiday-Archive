# Discrete Differential Geometry: Regge Gauss–Bonnet & Intrinsic Delaunay Cotangent Laplacians

- **Mathlib4 Suite:** `HolidayReggeIntrinsicDelaunayMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayReggeIntrinsicDelaunayVerified.lean`
- **Pure-Rust Numerical Oracle:** `regge_intrinsic_delaunay_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `1` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

On a closed triangulated polyhedral surface $M = (V, E, F)$ ($2E = 3F$), the **Regge discrete Gaussian curvature** at vertex $v$ is the angle defect $\kappa_v = 2\pi - \sum_{t \ni v} \theta_{v,t}$, which obeys the exact Discrete Gauss–Bonnet Theorem:

$$
\sum_{v \in V} \kappa_v = 2\pi V - \pi F = 2\pi (V - E + F) = 2\pi \chi(M).
$$

For discrete harmonic functions $L u = 0$ with cotangent weights $w_{ij} = \frac{1}{2}(\cot \alpha_{ij} + \cot \beta_{ij})$, obtuse non-Delaunay edges produce negative weights ($w_{ij} < 0$) that violate the Discrete Maximum Principle (DMP). Performing **Intrinsic Delaunay Edge Flipping (iDT)** preserves $\chi(M)$ and restores $w_{ij} \ge 0$ globally.

## 2. Verified Formal & Numerical Results

- **Exact Discrete Gauss–Bonnet Across Topologies:** Deformed Tetrahedron ($\chi = 2$, `err = 0.000e0`), Deformed Octahedron ($\chi = 2$, `err = 0.000e0`), Embedded Torus $T^2$ ($\chi = 0$, `err = 8.882e-16`).
- **Obtuse Quad Delaunay Flip:** Transforms negative weight `w_AC = -0.4000` into strictly positive `w_BD = +0.4000`.
- **Discrete Maximum Principle Restoration:** On a skinny obtuse star mesh with boundary values in $[0, 1]$, naive cotangent weights (`w_02 = -3.6833`) produce an unphysical negative interior undershoot `u_0 = -0.0833`, while iDT edge-flipping yields `min_w = +5.0667` and `0` DMP violations.
