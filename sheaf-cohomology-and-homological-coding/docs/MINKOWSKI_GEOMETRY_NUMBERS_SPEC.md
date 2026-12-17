# Minkowski Convex Body Theorem, Gauss 2D Lattice Reduction & Sharp Boundary Boundary Analysis

## Mathematical Formulation

**Minkowski's Convex Body Theorem** guarantees that any centrally symmetric convex body $K \subset \mathbb{R}^n$ with $\operatorname{vol}(K) > 2^n \det(\Lambda)$ contains a non-zero lattice vector $v \in \Lambda \setminus \lbrace 0 \rbrace$. In $n = 2$, Gauss–Lagrange lattice reduction preserves $\det(\Lambda)$ via unimodular shears and computes the exact shortest vector $\lambda_1(\Lambda)$ obeying the sharp **Hermite constant** bound

$$
\frac{\lambda_1(\Lambda)^2}{\det(\Lambda)} \le \gamma_2 = \frac{2}{\sqrt{3}} \approx 1.15470054 < \frac{4}{\pi} \approx 1.27323954,
$$

with exact equality attained by the hexagonal $A_2$ lattice (`a2_hermite_err = 0.000e0`) and `0/25` violations across heavily sheared lattices.

## Failure-Wall Control (Sharpness of Minkowski's $2^n$ Threshold)

On $\mathbb{Z}^2$ ($\det = 1$), the open square $K = (-1, 1)^2$ has volume **exactly** $2^2 \det(\mathbb{Z}^2) = 4.0$, yet contains **zero** non-zero integer lattice points (proved algebraically in Lean 4: $-1 < x < 1 \land -1 < y < 1 \implies x = 0 \land y = 0$). Enlarging by $\varepsilon = 0.01$ to $(-1.01, 1.01)^2$ ($\operatorname{vol} = 4.0804 > 4$) immediately captures $8$ non-zero lattice points.

## Verification Summary

- **Pure-Rust Oracle (`minkowski_geometry_numbers_oracle.rs`):** `gamma2 = 1.15470054`, `a2_hermite_err = 0.000e0`, `hermite_viol = 0/25`, `minkowski_viol = 0/25`, `max_ratio = 0.340879`; sharp boundary wall `open_cube_pts = 0` vs `enlarged_pts = 8`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
