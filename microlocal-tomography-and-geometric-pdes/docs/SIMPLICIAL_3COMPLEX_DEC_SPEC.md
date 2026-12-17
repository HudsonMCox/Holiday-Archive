# 3D Simplicial Complex DEC, Exact Chain Complex $\partial^2 = 0$ & Hodge Betti Numbers

## 1. Domain & Governing Mathematics

An oriented 3-dimensional simplicial chain complex

$$
0 \longrightarrow C_3 \xrightarrow{\partial_3} C_2 \xrightarrow{\partial_2} C_1 \xrightarrow{\partial_1} C_0 \longrightarrow 0
$$

satisfies the fundamental nilpotency identities $\partial_1 \partial_2 = 0$ and $\partial_2 \partial_3 = 0$ strictly because of alternating face orientation signs $(-1)^k$. By rank-nullity, the Betti numbers $b_k = \dim \ker \partial_k - \operatorname{rank} \partial_{k+1} = \dim \ker \Delta_k$ (dimensions of harmonic discrete Hodge $k$-forms) obey the Euler-Poincare identity:

$$
\chi(K) = c_0 - c_1 + c_2 - c_3 = b_0 - b_1 + b_2 - b_3.
$$

For the triangulated 3-sphere $S^3 = \partial \Delta^4$ ($5$ vertices, $10$ edges, $10$ triangles, $5$ tetrahedra), Poincare duality $b_k = b_{3-k}$ yields $(b_0, b_1, b_2, b_3) = (1, 0, 0, 1)$ and $\chi(S^3) = 0$. Removing the single interior 3-simplex from the solid tetrahedron $\Delta^3$ performs homological surgery $\Delta^3 \to S^2$, jumping $b_2: 0 \to 1$ and $\chi: 1 \to 2$.

## 2. Pure-Rust Numerical Oracle & Honest Unsigned-Boundary Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Triangulated 3-Sphere $S^3 = \partial \Delta^4$ | $\max \lvert \partial_1 \partial_2 \rvert$, $\max \lvert \partial_2 \partial_3 \rvert$ | Exact $0$ and $0$; Betti $= (1, 0, 0, 1)$; $\chi = 0$ |
| Homological Surgery ($\Delta^3 \to S^2$) | Betti numbers & Euler characteristic | $\Delta^3$: $(1, 0, 0, 0), \chi = 1$ vs. $S^2$: $(1, 0, 1, 0), \chi = 2$ |
| Honest Unsigned-Boundary Wall | Dropping $(-1)^k$ signs in $\partial_1 \partial_2$ | $\max \lvert \partial_{1,\mathrm{abs}} \partial_{2,\mathrm{abs}} \rvert = 2$ ($30$ nonzero entries; $\partial^2 = 0$ destroyed!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidaySimplicial3ComplexDecMaster.lean`):** Machine-checked proofs of exact 3D rank-nullity Euler-Poincare invariance, triangle and tetrahedron $\partial^2 = 0$, Hodge harmonicity characterization, and unsigned-boundary refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidaySimplicial3ComplexDecVerified.lean`):** Kernel-checked integer chain-complex and Betti theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
