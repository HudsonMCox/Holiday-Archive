# Willmore Elastic Surface Bending Energy, Conformal Sphere Invariance & Clifford Torus

- **Mathlib4 Suite:** `HolidayWillmoreElasticSurfaceMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayWillmoreElasticSurfaceVerified.lean`
- **Pure-Rust Numerical Oracle:** `willmore_elastic_surface_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

The **Willmore elastic bending energy** of a smooth closed immersed surface $\Sigma \subset \mathbb{R}^3$ with principal curvatures $k_1, k_2$ and mean curvature $H = (k_1 + k_2)/2$ is

$$
W(\Sigma) = \int_{\Sigma} H^2 \, dA = 4\pi \chi(\Sigma)/2 + \frac{1}{4} \int_{\Sigma} (k_1 - k_2)^2 \, dA.
$$

Round spheres achieve the global minimum $W(S^2) = 4\pi$ invariantly across all radii $R > 0$. Among genus-1 tori of revolution with aspect ratio $a = R/r > 1$, the Willmore energy obeys the exact closed form $W(a) = \pi^2 a^2 / \sqrt{a^2 - 1}$, whose unique global minimum (the Marques–Neves Willmore Conjecture) is attained at the **Clifford torus** $a = \sqrt{2}$ with $W = 2\pi^2$.

## 2. Verified Formal & Numerical Results

- **Conformal Sphere Invariance ($R = 0.5, 1.0, 3.0$):** $W = 4\pi = 12.566370614359$ (`max_err = 3.230e-7`); prolate ellipsoid ($c = 2.5a$) strictly exceeds $4\pi$ at `17.599814` (`+5.0334`).
- **Marques–Neves Clifford Torus ($R/r = \sqrt{2}$):** Quadrature yields `19.739208802179 = 2 pi^2` (`err = 2.842e-14`), strictly beating fat (`a=1.15`: `22.9843`) and thin (`a=3.0`: `31.4049`) tori.
- **Honest Degenerate Horn-Torus Wall ($a = 1.001 \to 1^+$):** Energy diverges as $O((a-1)^{-1/2})$ to `221.0774`.
