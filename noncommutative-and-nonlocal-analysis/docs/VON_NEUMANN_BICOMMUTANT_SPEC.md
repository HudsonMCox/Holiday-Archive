# von Neumann Double Commutant Theorem ($M'' = M$) & Upper-Triangular Boundary Analysis

## 1. Mathematical Overview

The **von Neumann Bicommutant Theorem (1929)** establishes that a unital **self-adjoint** ($\ast$-closed) subalgebra $M \subseteq B(\mathcal{H})$ is weakly/strongly closed if and only if it equals its double commutant:

$$
M'' = M, \qquad S' = \lbrace X \in B(\mathcal{H}) : XA = AX \;\forall A \in S \rbrace
$$

## 2. Numerical Oracle Verification (`von_neumann_bicommutant_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Block $\ast$-algebra $M = M_2 \oplus \mathbb{R} I_2 \subset M_4$ | $\dim M = \dim M' = \dim M'' = 5$, $M'' = M$ | `dim_m = dim_mp = dim_mpp = 5`, `m_err = 3.140e-16`, `comm_err = 0.000e0` | PASS |
| Maximal Abelian $\ast$-algebra $D_4$ | Self-commutant $D_4' = D_4'' = D_4$ ($\dim = 4$) | `d4_dim = 4`, `d4_err = 0.000e0` | PASS |
| Non-Self-Adjoint Upper-Triangular Wall $A \subset M_2$ | $\dim A = 3$, $A' = \mathbb{R} I_2$ ($\dim 1$), $A'' = M_2$ ($\dim 4 \ne 3$) | `wall_dim_a = 3`, `wall_dim_ap = 1`, `wall_dim_app = 4`, `wall_escape = 1.0000` | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Dropping $\ast$-closure breaks the Double Commutant Theorem even in finite dimension $n = 2$: the unital algebra $A$ of upper-triangular $2\times 2$ matrices ($\dim = 3$) has scalar commutant $A' = \mathbb{R} I_2$ ($\dim = 1$), so its bicommutant $A'' = M_2$ ($\dim = 4$) strictly escapes $A$ by unit Frobenius distance (`wall_escape = 1.0000` on $E_{10}$).

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`VonNeumannBicommutantMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`VonNeumannBicommutantStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
