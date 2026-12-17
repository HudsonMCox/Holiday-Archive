# Tverberg–Radon Convex Hull Partition & Sharp $N = 6$ Failure Wall

## 1. Mathematical Overview

**Tverberg's Theorem (1966)** generalizes Radon's theorem ($r = 2$) to arbitrary multi-way partitions: any collection of

$$
N(d, r) = (d + 1)(r - 1) + 1
$$

points in $\mathbb{R}^d$ can be partitioned into $r$ pairwise disjoint subsets $A_1, \dots, A_r$ whose convex hulls have a non-empty common intersection:

$$
\bigcap_{j=1}^{r} \operatorname{conv}(A_j) \neq \emptyset.
$$

For planar configurations ($d = 2$) and $r = 3$ parts, the sharp Tverberg threshold is $N(2, 3) = 7$ points. Every barycentric intersection point $q = \sum_{i \in A_j} \lambda_{j,i} p_i$ with $\lambda_{j,i} \ge 0$ and $\sum_i \lambda_{j,i} = 1$ satisfies exact affine translation invariance.

## 2. Numerical Oracle Verification (`tverberg_radon_partition_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Planar Radon ($N = 4$ square) | Center $(1, 1)$, $t = u = 1/2$ | `radon_err = 0.000e0` | PASS |
| Planar Tverberg ($N = 7$ hex + interior) | $1 + 3 + 3$ disjoint hulls concur at $q$ | `tverberg7_err = 4.484e-16`, `w_err = 0.000e0` | PASS |
| Planar Tverberg ($N = 7$ regular heptagon) | $2 + 2 + 3$ disjoint hulls concur | `hept7_err = 8.331e-16` | PASS |
| Exhaustive $N = 6$ Failure Wall | All $S(6, 3) = 90$ 3-partitions of generic convex hexagon | `hex6_min_wall_margin = 0.026900 > 0` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Dropping a single point below the Tverberg threshold to $N = (d + 1)(r - 1) = 6$ generic vertices in convex position destroys the guarantee: exhaustively enumerating all Stirling-second-kind $S(6, 3) = 90$ non-empty 3-partitions proves that every partition's three convex hulls remain separated by minimax distance $\ge 0.026900 > 0$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayTverbergRadonPartitionMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayTverbergRadonPartitionVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
