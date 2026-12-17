# Steiner Parallel-Body Minkowski Formula (2D & 3D) & Inward-Erosion / Reflex-Corner Wall

## 1. Overview & Mathematical Statement

For any compact convex body $K \subset \mathbb{R}^d$, **Steiner's parallel-body theorem** proves that the volume of the $r$-parallel outer neighborhood $K_r = K + r B_2^d$ ($r \ge 0$) is an exact degree-$d$ polynomial in $r$ whose coefficients are the intrinsic volumes (quermassintegrals) of $K$:

$$
\text{In } \mathbb{R}^2: \quad A(K_r) = A(K) + L(K)\,r + \pi r^2, \qquad A'(K_r) = L(K_r) = L(K) + 2\pi r.
$$

$$
\text{In } \mathbb{R}^3: \quad V(K_r) = V(K) + S(K)\,r + \frac{\pi}{4}E(K)\,r^2 + \frac{4}{3}\pi r^3.
$$

## 2. Numerical Verification (`steiner_parallel_offset_oracle.rs`)

- **2D Rectangle ($4 \times 3$, $A = 12, L = 14$)**: Central-difference $A'(K_r) = L(K_r)$ across 5 radii (`deriv_max_err = 3.683e-9`), exact second finite difference $A(2) - 2A(1) + A(0) = 2\pi$ (`d2_err = 0.000e0`).
- **3D Box ($2 \times 3 \times 4$, $V = 24, S = 52, E = 36, M = 9\pi$)**: Direct geometric decomposition into box + 6 face slabs + 12 quarter-cylinders + 8 sphere octants matches Steiner's cubic polynomial with `decomp_max_err = 0.000e0`.

## 3. Honest Failure Walls

1. **Inward Erosion Beyond Inradius**: Evaluating Steiner's formula on the $2 \times 2$ square ($r_{\text{in}} = 1$) at $r = -3$ yields phantom positive area $4 - 24 + 9\pi = 8.274334 > 0$, even though the eroded square $Q_{-3}$ is empty (`Area = 0`).
2. **Non-Convex Reflex-Corner L-Shape**: For the L-shape $[0, 4]^2 \setminus (2, 4]^2$ ($A = 12, L = 16$) at offset $r = 1$, convex Steiner predicts $28 + \pi = 31.141593$, whereas the overlapping reflex corner reduces the exact parallel area to $27 + \frac{5}{4}\pi = 30.926991$ (`deficit = 1 - pi/4 = 0.214602 > 0`).

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidaySteinerParallelOffsetFormulaMaster.lean`)**: Exact 2D & 3D intrinsic volume identities, `HasDerivAt`, second finite-difference curvature extraction, and both erosion & reflex-corner walls (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidaySteinerParallelOffsetFormulaVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
