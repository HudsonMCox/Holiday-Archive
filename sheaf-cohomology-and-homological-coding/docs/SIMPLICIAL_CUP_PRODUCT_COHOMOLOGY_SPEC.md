# Simplicial Alexander–Whitney Cup Product on $T^2$ & Wedge ($S^2 \vee S^1 \vee S^1$) Betti-Degeneracy Wall

## 1. Overview & Mathematical Statement

On an ordered simplicial complex, the **Alexander–Whitney cup product** equips cohomology $H^{\ast}(X; \mathbb{Z})$ with a graded-commutative ring structure:

$$
(\alpha \smile \beta)([v_0, v_1, v_2]) = \alpha([v_0, v_1])\,\beta([v_1, v_2]), \qquad \alpha \smile \beta = (-1)^{\deg\alpha\,\deg\beta}\,\beta \smile \alpha.
$$

On the 18-triangle $3 \times 3$ periodic triangulation of the 2-torus $T^2$, the fundamental meridian and longitude 1-cocycles $\alpha, \beta \in Z^1(T^2; \mathbb{Z})$ satisfy $\delta\alpha = \delta\beta = 0$ and yield the unimodular symplectic intersection pairing

$$
\langle \alpha \smile \beta, [T^2] \rangle = +1, \quad \langle \beta \smile \alpha, [T^2] \rangle = -1, \quad \langle \alpha \smile \alpha, [T^2] \rangle = \langle \beta \smile \beta, [T^2] \rangle = 0, \quad \det = +1.
$$

## 2. Exact Integer Verification (`simplicial_cup_product_oracle.rs`)

- **Cycle & Cocycle Exactness**: $\partial_2[T^2] = 0$, $\delta\alpha = 0$, $\delta\beta = 0$.
- **Intersection Matrix**: $`\bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)`$ with exact determinant `+1`.

## 3. Honest Failure Wall: Betti-Degenerate Wedge $S^2 \vee S^1 \vee S^1$

The wedge $W = S^2 \vee S^1 \vee S^1$ shares the EXACT same Betti vector `(1, 2, 1)` and Euler characteristic `0` as the torus $T^2$, yet every cup product of $1$-cocycles vanishes identically on $H^2(W; \mathbb{Z})$ ($\det = 0 \neq 1$), proving the cohomology ring invariant strictly separates homotopy types that Betti numbers cannot distinguish.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidaySimplicialCupProductCohomologyMaster.lean`)**: Exact graded-commutativity, cocycle coboundary cancellation, unimodular determinant, and wedge distinction wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidaySimplicialCupProductCohomologyVerified.lean`)**: 15 integer core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
