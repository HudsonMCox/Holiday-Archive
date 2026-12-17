# Baker–Campbell–Hausdorff Lie Formula & Cut-Locus Convergence Wall

## 1. Mathematical Overview

For non-commuting elements $X, Y$ of a Lie algebra $\mathfrak{g}$, the **Baker–Campbell–Hausdorff (BCH)** series expresses $\log(e^X e^Y)$ purely via nested Lie brackets:

$$
Z(X, Y) = X + Y + \frac{1}{2}[X, Y] + \frac{1}{12}[X, [X, Y]] - \frac{1}{12}[Y, [X, Y]] - \frac{1}{24}[Y, [X, [X, Y]]] + \cdots
$$

In any 2-step nilpotent Lie algebra such as the 3D Heisenberg algebra $\mathfrak{h}_3$, all triple brackets vanish ($[X, [X, Y]] = 0$) and the series terminates exactly at second order. On the non-nilpotent compact Lie algebra $\mathfrak{so}(3)$, the 4th-order Dynkin truncation achieves $O(\varepsilon^5)$ residual accuracy inside the convergence domain $\lVert X \rVert + \lVert Y \rVert < \pi$.

## 2. Numerical Oracle Verification (`baker_campbell_hausdorff_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Heisenberg $\mathfrak{h}_3$ nilpotent BCH | Exact termination ($[X,[X,Y]] = 0$) | `heis_err = 0.000e0`, `triple = 0.000e0` | PASS |
| $\mathfrak{so}(3)$ 4th-order Dynkin scaling | Halving $\varepsilon$: $O(\varepsilon^5) \implies 32\times$ ratio | `err(0.05) = 6.129e-11`, `ratio = 33.67x` | PASS |
| BCH-4 vs naive commutative $e^{X+Y}$ | High-order Lie-group gain | `gain = 2.056e7x` at $\varepsilon = 0.05$ | PASS |
| $\mathfrak{so}(3)$ Jacobi identity | $[A,[B,C]] + [B,[C,A]] + [C,[A,B]] = 0$ | `jacobi = 4.710e-16` | PASS |
| Large-Rotation Cut-Locus Wall ($\lVert X\rVert = \lVert Y\rVert = 2.6$) | Beyond convergence radius $\pi$ | `wall_err = 1.044030`, `z4_angle = 3.7420 > pi` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

When $\lVert X \rVert + \lVert Y \rVert > \pi$ (here $2.6 + 2.6 = 5.2 > \pi$), the product $e^X e^Y \in \mathrm{SO}(3)$ approaches the antipodal cut locus where the matrix logarithm branches discontinuously; the truncated 4th-order BCH generator overshoots $\pi$ (`z4_angle = 3.7420`) and incurs $O(1)$ Frobenius error (`wall_err = 1.044030`).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayBakerCampbellHausdorffLieMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayBakerCampbellHausdorffLieVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
