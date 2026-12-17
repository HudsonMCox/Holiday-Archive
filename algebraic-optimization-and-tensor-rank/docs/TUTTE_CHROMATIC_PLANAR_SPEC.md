# Chromatic Polynomial Deletion-Contraction, Platonic Euler Formula & Kuratowski Wall

## 1. Domain & Governing Mathematics

The chromatic polynomial $P(G, k)$ counts proper $k$-colorings of a graph $G$ and obeys the exact deletion-contraction recurrence (a specialization of the Tutte polynomial $T_G(x, y)$):

$$
P(G, k) = P(G - e, k) - P(G / e, k).
$$

For every connected simple planar graph with $V \ge 3$ vertices, $E$ edges, and $F$ faces, Euler's polyhedral identity $V - E + F = 2$ combined with face-degree counting ($3F \le 2E$, or $4F \le 2E$ when triangle-free) forces the sharp topological edge bounds:

$$
E \le 3V - 6, \qquad E \le 2V - 4 \quad (\text{triangle-free}).
$$

Violating these inequalities certifies non-planarity immediately for the two minimal Kuratowski obstructions $K_5$ ($E = 10 > 9$) and $K_{3,3}$ ($E = 9 > 8$).

## 2. Pure-Rust Numerical Oracle & Honest Kuratowski Non-Planar Walls

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Exact Deletion-Contraction ($K_4, C_5, K_{3,3}$) | Symbolic match & evaluations | $P(K_4, 4) = 24$, $P(C_5, 2) = 0$, $P(C_5, 3) = 30$, $P(K_{3,3}, 2) = 2$ |
| All 5 Platonic Polyhedra | $V - E + F = 2$ & $E \le 3V - 6$ | $0 / 5$ Euler violations, $0 / 5$ edge-bound violations |
| Honest Kuratowski Wall #1 ($K_5$) | Planar edge bound & 4-colorability | $E = 10 > 3V - 6 = 9$ (non-planar, $P(K_5, 4) = 0$) |
| Honest Kuratowski Wall #2 ($K_{3,3}$) | Triangle-free planar edge bound | $E = 9 > 2V - 4 = 8$ (non-planar despite bipartite!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayTutteChromaticPlanarMaster.lean`):** Machine-checked proofs of $P(K_4, k)$ and $P(C_5, k)$ expansions, Euler planar and triangle-free bounds, all 5 Platonic polyhedra, minimum-degree $< 6$, and Kuratowski non-planarity refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayTutteChromaticPlanarVerified.lean`):** Kernel-checked integer chromatic & Euler-Kuratowski theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
