# 3D Frenet–Serret Moving Frame $(T, N, B)$, Helix Curvature/Torsion & Singular Cusp Boundary Analysis

## Mathematical Formulation

Along the unit-speed circular helix $\gamma(s) = \bigl(a\cos(s/c),\, a\sin(s/c),\, b s/c\bigr)$ with Pythagorean parameters $(a, b, c) = (3, 4, 5)$, the right-handed orthonormal **Frenet–Serret frame** $(T, N, B) \in \mathrm{SO}(3)$ obeys the skew-symmetric Cartan structure equations with constant curvature $\kappa = a/c^2 = 3/25 = 0.12$ and constant torsion $\tau = b/c^2 = 4/25 = 0.16$:

$$
\begin{pmatrix} T' \\ N' \\ B' \end{pmatrix} = \begin{pmatrix} 0 & \kappa & 0 \\ -\kappa & 0 & \tau \\ 0 & -\tau & 0 \end{pmatrix} \begin{pmatrix} T \\ N \\ B \end{pmatrix}, \qquad \sqrt{\kappa^2 + \tau^2} = \frac{1}{c} = 0.20.
$$

Across 40 arc-length stations, orthonormality (`1.110e-16`), $\det([T, N, B]) = 1$ (`2.220e-16`), and all 9 Frenet–Serret equations (`2.776e-17`) hold to machine epsilon.

## Failure-Wall Control (Neil's Semicubical Cusp Singularity)

On the singular cusp curve $\gamma(t) = (t^3, t^2, 0)$, the tangent speed $\lVert \gamma'(t) \rVert = \lvert t \rvert \sqrt{9 t^2 + 4}$ vanishes at $t = 0$, destroying the Frenet frame and driving curvature $\kappa(t) = 6 / \bigl(\lvert t \rvert (9 t^2 + 4)^{3/2}\bigr)$ to explode by $1{,}033.94\times$ from $7.2538$ at $t = 10^{-1}$ to $7{,}500.00$ at $t = 10^{-4}$.

## Verification Summary

- **Pure-Rust Oracle (`frenet_serret_curvature_oracle.rs`):** `kappa = 0.1200`, `tau = 0.1600`, `max_frame_err = 1.110e-16`, `max_det_err = 2.220e-16`, `max_fs_err = 2.776e-17`; cusp wall `k_1e1 = 7.2538`, `k_1e4 = 7500.00`, `blowup_ratio = 1033.94`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
