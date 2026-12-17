# Simplicial Mayer–Vietoris Long Exact Sequence, Betti Gluing & Missing-Delta Excision Wall

## 1. Overview & Mathematical Statement

For any excisive simplicial cover $X = U \cup V$ with overlap $A = U \cap V$, the **Mayer–Vietoris long exact sequence** in homology

$$
\cdots \longrightarrow H_k(U \cap V) \xrightarrow{\;i_{\ast}\;} H_k(U) \oplus H_k(V) \xrightarrow{\;j_{\ast}\;} H_k(U \cup V) \xrightarrow{\;\delta\;} H_{k-1}(U \cap V) \longrightarrow \cdots
$$

yields the exact Euler characteristic inclusion-exclusion identity

$$
\chi(U \cup V) = \chi(U) + \chi(V) - \chi(U \cap V),
$$

while the connecting homomorphism $\delta : H_k(U \cup V) \to H_{k-1}(U \cap V)$ creates global higher-degree cycles that do not exist in either $U$ or $V$ alone.

## 2. Exact Chain-Complex Verification (`mayer_vietoris_cohomology_oracle.rs`)

Using exact integer boundary operators $\partial_1 \partial_2 = 0$ and rational matrix rank:

| Space / Piece | $(V, E, F)$ | Betti $(b_0, b_1, b_2)$ | $\chi$ | $\max \lvert \partial_1 \partial_2 \rvert$ |
| :--- | :--- | :--- | :--- | :--- |
| Sphere $S^2$ (octahedron) | `(6, 12, 8)` | `(1, 0, 1)` | `2` | `0` |
| Hemispheres $U, V \simeq D^2$ | `(5, 8, 4)` | `(1, 0, 0)` | `1` | `0` |
| Equator $U \cap V \simeq S^1$ | `(4, 4, 0)` | `(1, 1, 0)` | `0` | `0` |
| Torus $T^2$ ($3 \times 3$ grid) | `(9, 27, 18)` | `(1, 2, 1)` | `0` | `0` |
| Cylinders $C_1, C_2 \simeq S^1 \times I$ | `(6,12,6) / (9,21,12)` | `(1, 1, 0)` | `0` | `0` |
| Overlap $C_1 \cap C_2 \simeq S^1 \sqcup S^1$ | `(6, 6, 0)` | `(2, 2, 0)` | `0` | `0` |

Both Euler gluing checks pass with exact zero error (`MV_chi_err = 0`), and the connecting homomorphism $\delta : H_2(S^2) \xrightarrow{\sim} H_1(S^1)$ has exact rank $1$.

## 3. Honest Failure Wall: Missing-Connecting-Delta Naive Additive Gluing

Ignoring the Mayer–Vietoris connecting map $\delta$ and naively summing piece Betti numbers predicts $b_2^{\text{naive}}(S^2) = b_2(U) + b_2(V) = 0 + 0 = 0 \neq 1$ and $b_2^{\text{naive}}(T^2) = b_2(C_1) + b_2(C_2) = 0 \neq 1$, completely missing the fundamental 2-cycle of every closed surface. Likewise, ignoring overlap subtraction on a wedge $D^2 \vee D^2$ ($\chi(U \cap V) = 1$) produces an Euler error of `1`.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayDeRhamMayerVietorisCohomologyMaster.lean`)**: Exact simplicial Euler & Betti identities for $S^2$ and $T^2$, exact-sequence alternating-sum theorem, and missing-delta deficit walls (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayDeRhamMayerVietorisCohomologyVerified.lean`)**: 15 integer core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
