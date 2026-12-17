# Hodge Star Involution, Exact Simplicial $S^3 = \partial \Delta^4$ Homology & Non-Closed $B^3$ Wall

## Overview

This suite formally verifies the Hodge star sign involution $\star^2 = (-1)^{k(n-k)}$ on exterior forms $\Lambda^k(\mathbb{R}^n)$ and exact simplicial chain-complex homology on the closed 3-sphere $S^3 = \partial \Delta^4$ (exact $\partial_k \partial_{k+1} = 0$, Betti numbers $(1, 0, 0, 1)$, Poincaré duality $\beta_k = \beta_{3-k}$, and $\chi(S^3) = 0$), contrasted with the **non-closed manifold boundary wall** on the 3-ball $B^3 = \Delta^3$ where $\partial B^3 = S^2 \ne \emptyset$ breaks closed Poincaré duality ($\beta_0 = 1 \ne 0 = \beta_3$).

## Mathematical Formulation

For the simplicial chain complex $0 \to C_3 \xrightarrow{\partial_3} C_2 \xrightarrow{\partial_2} C_1 \xrightarrow{\partial_1} C_0 \to 0$ with $\partial_k \partial_{k+1} = 0$:

$$
\beta_k = \dim \ker \partial_k - \dim \operatorname{im} \partial_{k+1},
\qquad
\chi(M) = \sum_{k=0}^3 (-1)^k f_k = \sum_{k=0}^3 (-1)^k \beta_k.
$$

1. **Hodge Star Involution**: in 3D Euclidean space, $k(3 - k)$ is always even so $\star^2 = +1$ for all $k \in \lbrace 0, 1, 2, 3 \rbrace$; in 4D, $\star^2$ alternates $(+1, -1, +1, -1, +1)$.
2. **Closed 3-Sphere $S^3 = \partial \Delta^4$**: $f$-vector $(5, 10, 10, 5)$ with boundary ranks $(4, 6, 4)$ yields exact $\partial_1 \partial_2 = 0$, $\partial_2 \partial_3 = 0$, Betti vector $(1, 0, 0, 1)$, Poincaré duality $\beta_0 = \beta_3 = 1$, $\beta_1 = \beta_2 = 0$, and $\chi(S^3) = 0$.
3. **Honest Failure Wall (3-Ball $B^3 = \Delta^3$ with Boundary)**: $f$-vector $(4, 6, 4, 1)$ with boundary ranks $(3, 3, 1)$ yields Betti vector $(1, 0, 0, 0)$, breaking closed Poincaré duality by $\beta_0 - \beta_3 = 1$ and giving $\chi(B^3) = 1 \ne 0$.

## Pure-Rust (`-O`) Exact Integer Oracle Summary

| Metric | Exact `i64` Value | Expected | Status |
| :--- | :--- | :--- | :--- |
| $S^3$ boundary nilpotency $\max \lvert \partial_k \partial_{k+1} \rvert$ | $0$ | exact $0$ | PASS |
| $S^3$ Betti numbers $(\beta_0, \beta_1, \beta_2, \beta_3)$ | $(1, 0, 0, 1)$ | $\beta_k = \beta_{3-k}$, $\chi = 0$ | PASS |
| Wall: $B^3$ Betti numbers | $(1, 0, 0, 0)$ | $\beta_0 - \beta_3 = 1 \ne 0$ | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`HodgeStarDeRhamPoincareMathlib.lean`)**: 16 theorems (Euler-Poincaré identities, $S^3$ vs $B^3$ Betti equations, Hodge sign parities, derivative identity, and non-closed Poincaré disproofs).
- **Standalone Zero-Mathlib (`HodgeStarDeRhamPoincareStandalone.lean`)**: 18 theorems (15 core exact integer theorems + 3 live Holiday SOS certificates: `10x10` Hodge Laplacian $d\delta+\delta d$, `8x8` de Rham Poincaré duality, `6x6` simplicial boundary kernel).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
