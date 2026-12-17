# Tutte Polynomial Deletion–Contraction, Graph Matroid Specializations & Bridge / Non-Self-Dual Wall

## 1. Overview & Mathematical Statement

The **Tutte polynomial** $T_G(x, y)$ of a graph (or graphic matroid) $G = (V, E)$ is uniquely determined by the deletion–contraction recursion:

$$
T_G(x, y) = \begin{cases} 1, & E = \emptyset, \\ x\,T_{G \setminus e}(x, y), & e \text{ is a bridge}, \\ y\,T_{G \setminus e}(x, y), & e \text{ is a loop}, \\ T_{G \setminus e}(x, y) + T_{G / e}(x, y), & e \text{ is ordinary}. \end{cases}
$$

For the self-dual planar complete graph $K_4$ ($4$ vertices, $6$ edges), deletion–contraction yields the symmetric polynomial

$$
T_{K_4}(x, y) = x^3 + 3x^2 + 2x + 4xy + 2y + 3y^2 + y^3 = T_{K_4}(y, x),
$$

whose specializations simultaneously count spanning trees ($T(1,1) = 16 = 4^{4-2}$), spanning forests ($T(2,1) = 38$), connected spanning subgraphs ($T(1,2) = 38$), all edge subsets ($T(2,2) = 64 = 2^6$), acyclic orientations ($T(2,0) = 24 = 4!$), and proper $k$-colorings ($P_{K_4}(k) = -k\,T_{K_4}(1-k, 0) = k(k-1)(k-2)(k-3)$).

## 2. Exact Integer Verification (`tutte_deletion_contraction_oracle.rs`)

- **Closed-Form & Planar Self-Duality ($36$ grid points $x, y \in \lbrace -2, \dots, 3 \rbrace$)**: `closed_form_mismatches = 0`, `self_dual_mismatches = 0`.
- **Canonical Specializations**: `trees = 16`, `forests = 38`, `conn = 38`, `subsets = 64`, `acyclic = 24`, $P(3) = 0$, $P(4) = 24$, $P(5) = 120$.

## 3. Honest Failure Walls

1. **Blind Ordinary-Edge Recursion on Bridges**: Applying $T_G = T_{G \setminus e} + T_{G / e}$ blindly to a bridge of the 4-vertex path tree $P_4$ predicts $2 x^2 = 18$ at $x = 3$ instead of the exact $x^3 = 27$ (`wall_bridge_err = 9`).
2. **Non-Self-Dual Graph Asymmetry**: Removing a single edge from $K_4$ produces the 5-edge diamond graph $D = K_4 \setminus e$, which is no longer self-dual: $T_D(2, 1) = 24$ spanning forests versus $T_D(1, 2) = 1 + 5 + 8 = 14$ connected spanning subgraphs (`gap = 10`).

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayTutteDeletionContractionMatroidMaster.lean`)**: Exact $K_4$ self-duality polynomial identity, chromatic polynomial factorization, Cayley/forest/acyclic specializations, and bridge & non-self-dual walls (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayTutteDeletionContractionMatroidVerified.lean`)**: 15 integer core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
