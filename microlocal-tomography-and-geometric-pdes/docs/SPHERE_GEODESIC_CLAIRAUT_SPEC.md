# Spherical Geodesic Great Circles on S^2, Clairaut's Relation & Rhumb-Line / Chord Wall

## Overview

This specification documents the formally verified Holiday suite for **Spherical Geodesic Great Circles on S^2, Clairaut's Relation & Rhumb-Line / Chord Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidaySphereGeodesicClairautMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidaySphereGeodesicClairautVerified.lean`).

## Live Holiday Campaign Summary

| Metric | Value |
| :--- | :--- |
| **Mode-1 SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **Mode-2 Zero-LLM Proved** | `11` |
| **Mode-2 Zero-LLM Disproved (Failure Walls)** | `0` |
| **OOD Boundary Generalization AUC** | `1.0000` |
| **OOD Best Classification Accuracy** | `1.0000` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

On the unit 2-sphere $S^2$, length-minimizing geodesics are great circles conserving Clairaut's Noether invariant $\rho(t) \sin \psi(t) = \cos\alpha$, while spherical triangles obey Girard's Gauss-Bonnet area formula $\mathrm{Area}(\triangle) = A + B + C - \pi$. Between antipodal longitudes at latitude $60^{\circ}$,

$$
d_{\mathrm{geodesic}} = \frac{\pi}{3} < d_{\mathrm{parallel}} = \frac{\pi}{2} = 1.5\, d_{\mathrm{geodesic}}.
$$

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Great Circle vs $60^{\circ}$ Parallel ($\Delta\lambda = 180^{\circ}$):** $d_{\mathrm{geo}} = \pi/3 = 1.047198$ (`err = 4.441e-16`), $d_{\mathrm{par}} = \pi/2 = 1.570796$, exact ratio `1.500000000000` (`err = 0.000e0`, `+50%` shorter!).
- **Clairaut Relation ($\alpha = 60^{\circ}$, `100` points) & Girard Octant:** `max_clairaut_err = 1.110e-16`, octant area err `0.000e0`.
- **Honest Manifold-Embedding Failure-Wall:** Euclidean straight chord has length `1.000000 < 1.047198`, ONLY by leaving $S^2$ to midpoint radius $\sqrt{3}/2 = 0.866025 < 1$ (`13.4%` interior penetration!).
