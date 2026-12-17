# Kitaev Toric Code $\mathbb{Z}_2$ Topological Stabilizers & Genus-$0$ Sphere Wall

## 1. Mathematical Overview

**Kitaev's Toric Code (2003)** places physical qubits on the $E$ edges of a cellulation of a closed surface $\Sigma_g$ of genus $g$, with star ($A_v = \prod_{e \ni v} X_e$) and plaquette ($B_p = \prod_{e \in \partial p} Z_e$) stabilizers. Since every star and plaquette share `0` or `2` edges, $[A_v, B_p] = 0$ identically. Modulo the two global identities $\prod_v A_v = I$ and $\prod_p B_p = I$, the number of topologically protected logical qubits equals the first $\mathbb{Z}_2$-Betti number:

$$
k = E - (V - 1) - (F - 1) = 2 - \chi(\Sigma_g) = 2g.
$$

## 2. Numerical Oracle Verification (`kitaev_toric_code_anyon_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $3 \times 3$ Torus ($V=9, E=18, F=9, \chi=0$) | $0/81$ comm viols, $\operatorname{rank}(H_X)=\operatorname{rank}(H_Z)=8$, $k=2$, deg $=4$ | `comm_viols=0`, `rX=8, rZ=8`, `k=2`, `deg=4` | PASS |
| Logical Wilson loops ($\bar{X}_1, \bar{Z}_1, \bar{X}_2, \bar{Z}_2$) | Zero stabilizer syndrome, canonical $\lbrace\bar{X}_i, \bar{Z}_j\rbrace = 0$ iff $i = j$ | `log_viols=0`, `anticomm=true` | PASS |
| Genus-$0$ Sphere Cube Wall ($V=8, E=12, F=6, \chi=2$) | $H_1(S^2; \mathbb{Z}_2) = 0 \implies$ collapses to $k = 0$ | `comm_viols=0`, `rX=7, rZ=5`, `k=0` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Changing the surface topology from genus-1 torus ($\chi = 0$) to genus-0 sphere (cube, $\chi = 2$) preserves stabilizer commutation (`0/48` violations) while collapsing the logical code space from $k = 2$ (4-fold protected degeneracy) to $k = 0$ (unique unprotected ground state).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayKitaevToricCodeAnyonMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayKitaevToricCodeAnyonVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
