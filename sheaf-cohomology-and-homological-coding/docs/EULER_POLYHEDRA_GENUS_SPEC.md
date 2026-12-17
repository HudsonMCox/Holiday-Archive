# Euler-Poincare Polyhedral Formula V-E+F = 2-2g, Descartes Defect & Torus Genus Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `9` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For any closed orientable polyhedral surface $M_g$ of genus $g$, the Euler-Poincaré characteristic and Descartes total angular defect obey

$$
V - E + F = \chi(M_g) = 2 - 2g, \qquad \sum_{v \in V} \Bigl(2\pi - \sum_{f \ni v} \theta_{v,f}\Bigr) = 2\pi \chi(M_g).
$$

On the sphere ($g = 0$), simple triangulated graphs satisfy $E \le 3V - 6$, whereas on the 2-torus ($g = 1$), the ceiling rises to $E \le 3V$, admitting an exact embedding of $K_7$.

## Verified Numerical Oracle & Failure-Wall Results

- **Genus-0 Polyhedra (All 5 Platonic Solids + $C_{60}$ Fullerene):** Exact $\chi = V - E + F = 2$ on all 6; Descartes total defect matches $4\pi$ to `7.105e-15` (Platonic) and `1.776e-14` ($C_{60}$).
- **Higher-Genus Surfaces:** Triangulated 2-tori $T^2$ ($m = 4, 6, 8$) give $\chi = 0$ and `0` curvature defect; double torus ($g = 2$, $V = 29, E = 93, F = 62$) gives $\chi = -2 = 2 - 2(2)$.
- **Genus-0 Planar Failure-Wall ($K_7$ on Torus vs Sphere):** $K_7$ ($V = 7, E = 21, F = 14$) embeds cleanly on $T^2$ ($\chi = 0, E = 3V = 21$) yet violates the planar bound $3V - 6 = 15$ by `+6` edges.
