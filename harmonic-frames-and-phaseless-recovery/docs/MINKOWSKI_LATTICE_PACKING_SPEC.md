# Minkowski Geometry of Numbers, Hermite Constants & Optimal Sphere Packings ($A_2 / D_4 / E_8$)

## 1. Domain & Governing Mathematics

Minkowski's Convex Body Theorem guarantees that any centrally symmetric convex body $K \subset \mathbb{R}^d$ with volume strictly exceeding $2^d \det(\Lambda)$ contains a nonzero lattice vector $v \in \Lambda \setminus \lbrace 0 \rbrace$. The shortest-vector ratio defines Hermite's constant

$$
\gamma_d = \sup_{\Lambda} \frac{\lambda_1(\Lambda)^2}{\det(\Lambda)^{2/d}},
$$

which governs optimal lattice sphere-packing density $\Delta_d = V_d(1)(\gamma_d / 4)^{d/2}$. In dimension $d = 2$ ($A_2$ hexagonal lattice, $\gamma_2 = 2/\sqrt{3}$), $d = 4$ ($D_4$, $\gamma_4 = \sqrt{2}$), and $d = 8$ ($E_8$, Viazovska 2016, $\gamma_8 = 2$), optimal lattices strictly beat cubic $\mathbb{Z}^d$ packings by factors of $2 / \sqrt{3}$, $2$, and $16\times$ respectively:

$$
\Delta_{E_8} = \frac{\pi^4}{384} = 16 \cdot \frac{\pi^4}{6144} = 16\,\Delta_{\mathbb{Z}^8}.
$$

For 2D lattices, Lagrange-Gauss reduction uses unimodular shears $v \mapsto v - k u$ preserving $\det([u, v])$ and satisfying the Lagrange Gram identity $\lVert u \rVert^2 \lVert v \rVert^2 - (u \cdot v)^2 = (\det [u, v])^2$.

## 2. Pure-Rust Numerical Oracle & Honest Minkowski Tightness Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Optimal Lattices vs. Cubic $\mathbb{Z}^d$ | Density $\Delta_{\Lambda}$ vs. $\Delta_{\mathbb{Z}^d}$ | $A_2$: $1.155\times$; $D_3$/FCC: $1.414\times$; $D_4$: $2.000\times$; $E_8$: $16.0\times$ ($0.253670$ vs. $0.015854$) |
| $500$ Skewed 2D Lattices (Lagrange-Gauss SVP) | Minkowski disk & Hermite $\gamma_2$ violations | $0 / 500$ Minkowski violations, $0 / 500$ Hermite violations ($\max = 1.103896 < 1.154701$) |
| Honest Minkowski Tightness Wall | Open box $(-1, 1)^2$ ($\mathrm{Vol} = 4 = 2^2 \det \mathbb{Z}^2$) | $0$ nonzero $\mathbb{Z}^2$ points (strict $> 2^d \det \Lambda$ required) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayMinkowskiLatticePackingMaster.lean`):** Machine-checked proofs of exact $E_8 / \mathbb{Z}^8 = 16\times$ and $D_4 / \mathbb{Z}^4 = 2\times$ density ratios, Lagrange 2D Gram determinant identity, unimodular shear invariance, Hermite inequalities, and refutations of sub-threshold open disks (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayMinkowskiLatticePackingVerified.lean`):** Pure kernel-checked integer lattice geometry theorems combined with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
