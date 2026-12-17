# Fubini–Study Projective Geometry, Hopf Isometry & Chordal / $SL(2,\mathbb{C})$ Walls

## 1. Mathematical Overview

On complex projective space $\mathbb{CP}^1 \cong S^2(\tfrac{1}{2})$, the **Fubini–Study distance**

$$
d_{\mathrm{FS}}([\psi], [\phi]) = \arccos\lvert\langle\psi \mid \phi\rangle\rvert
$$

is the unique $U(2)$-invariant, phase-gauge-invariant Riemannian geodesic distance. Under the **Hopf fibration** $[\psi] \mapsto \mathbf{r}_\psi \in S^2$, $d_{\mathrm{FS}}([\psi],[\phi]) = \tfrac{1}{2}\arccos(\mathbf{r}_\psi \cdot \mathbf{r}_\phi)$, the Wirtinger area is $\operatorname{Vol}_{\mathrm{FS}}(\mathbb{CP}^1) = \pi$, and the **Bargmann 3-point invariant** $\Delta_3(\psi_1,\psi_2,\psi_3) = \langle\psi_1|\psi_2\rangle\langle\psi_2|\psi_3\rangle\langle\psi_3|\psi_1\rangle$ encodes half the geodesic triangle's solid angle $\Omega / 2$.

## 2. Numerical Oracle Verification (`fubini_study_projective_geom_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Phase gauge & $U(2)$ invariance | $d_{\mathrm{FS}}(e^{i\alpha}U\psi, e^{i\beta}U\phi) = d_{\mathrm{FS}}(\psi,\phi)$ | `gauge_err = 3.89e-16`, `u_err = 3.89e-16` | PASS |
| Hopf fibration Bloch isometry | $d_{\mathrm{FS}} = \frac{1}{2}\arccos(\mathbf{r}_\psi \cdot \mathbf{r}_\phi)$ | `hopf_err = 5.55e-17` | PASS |
| Bargmann octant triangle ($\Omega = \pi/2$) | $\arg\Delta_3 = \pi/4$, $\lvert\Delta_3\rvert = \prod \cos d_{ij}$ | `barg_ph_err = 0.000e0`, `barg_mod_err = 0.000e0` | PASS |
| Wirtinger volume of $\mathbb{CP}^1$ | $\int_0^{\pi/2} 2\pi\sin r\cos r\,dr = \pi$ | `vol_err = 1.06e-13` | PASS |
| Dual Wall: Chordal gauge violation & $SL(2,\mathbb{C})$ boost | $\lVert\psi - (-\psi)\rVert_2 = 2$ vs $d_{\mathrm{FS}} = 0$; boost $\eta = 1.5$ distorts $d_{\mathrm{FS}}$ | `wall_chord = 2.0000`, `wall_sl2c = 0.7357` rad | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Dropping projective quotient invariance (using the ambient Hilbert chordal metric $\lVert \psi - \phi \rVert_2$) produces a maximal distance of `2.0000` between physically identical rays $\psi$ and $-\psi$ ($d_{\mathrm{FS}} = 0$). Extending the symmetry group from $U(2)$ to non-unitary $SL(2,\mathbb{C})$ boosts $\operatorname{diag}(e^\eta, e^{-\eta})$ at $\eta = 1.5$ breaks Fubini–Study isometry by `0.7357` rad.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayFubiniStudyProjectiveGeomMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayFubiniStudyProjectiveGeomVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
