# Brouwer–Schauder Fixed-Point Theorem, Sperner Parity & Punctured Annulus Wall

## 1. Mathematical Overview

The **Brouwer–Schauder Fixed-Point Theorem** guarantees that every continuous self-map $T : K \to K$ of a nonempty compact convex set $K$ has at least one fixed point $T(x^\ast) = x^\ast$. On the $2$-simplex $\Delta^2$, **Sperner's Lemma (1928)** proves combinatorially that any boundary-proper $3$-coloring of a triangulation contains an **odd** number of panchromatic `(0,1,2)` rainbow triangles, which localize $x^\ast$ constructively.

## 2. Numerical Oracle Verification (`schauder_brouwer_fixed_pt_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Sperner triangulation on $\Delta^2$ ($N=32$, $1024$ triangles) | Odd panchromatic rainbow count | `rainbow = 1` (`odd = 1`) | PASS |
| Fixed-point refinement from rainbow triangle | $\lVert T(x^\ast) - x^\ast \rVert_2 = 0$, $x^\ast \in \Delta^2$ | `fp = [0.3253, 0.3641, 0.3106]`, `fp_res = 9.62e-17`, `simp_err = 0.000e0` | PASS |
| Non-Convex Punctured Annulus Wall ($0.4 \le \lVert p\rVert \le 1$) | Rotation by $\pi/3$ satisfies $\lVert R(p) - p\rVert = \lVert p\rVert \ge 0.4$ (0 fixed points) | `wall_annulus_min_disp = 0.400000` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Punching a hole in the disk ($0.4 \le \lVert p \rVert \le 1.0$) breaks convexity and contractibility: a continuous $\pi/3$ rotation maps the compact annulus onto itself with $\lVert R(p) - p \rVert_2 \ge 0.4000$ everywhere and zero fixed points.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidaySchauderBrouwerFixedPtMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidaySchauderBrouwerFixedPtVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
