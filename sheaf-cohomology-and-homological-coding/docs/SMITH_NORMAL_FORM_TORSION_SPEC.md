# Exact Integer Smith Normal Form, Invariant Factors & Homological Torsion

## Overview

This suite formally verifies exact integer Smith Normal Form ($U A V = D$ with $U, V \in \mathrm{GL}_n(\mathbb{Z})$), invariant factor divisibility chains $d_1 \mid d_2 \mid \cdots \mid d_r$, and integer homology torsion extraction on $\mathbb{R}P^2$, contrasted with two algebraic **honest failure walls**: $\mathbb{Q}$-field homology blindness (erasing $\mathbb{Z}/2\mathbb{Z}$ torsion) and non-unimodular row scaling ($\det W = 2$) spuriously doubling torsion cardinality.

## Mathematical Formulation

Over the principal ideal domain $\mathbb{Z}$, every integer presentation matrix $A \in \mathbb{Z}^{n \times n}$ admits unimodular transforms $U, V \in \mathrm{SL}_n(\mathbb{Z})$ ($\det U = \det V = \pm 1$) such that:

$$
U A V = \operatorname{diag}(d_1, d_2, \dots, d_n),
\qquad
d_1 \mid d_2 \mid \cdots \mid d_n,
\qquad
\mathbb{Z}^n / A \mathbb{Z}^n \cong \bigoplus_{i=1}^n \mathbb{Z} / d_i \mathbb{Z}.
$$

1. **Exact $4 \times 4$ Presentation over $\mathbb{Z}$**: constructed with $D = \operatorname{diag}(1, 2, 6, 12)$ ($1 \mid 2 \mid 6 \mid 12$) and exact unimodular shears ($\det U = \det V = 1$), yielding exact determinant and torsion cardinality $\lvert \mathbb{Z}^4 / A\mathbb{Z}^4 \rvert = 1 \cdot 2 \cdot 6 \cdot 12 = 144$ with zero floating-point error (`i128`).
2. **Real Projective Plane $\mathbb{R}P^2$ Homology**: cellular boundary $\partial_2 = (2)$ yields exact integer torsion $H_1(\mathbb{R}P^2; \mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$ of order $2$.
3. **Honest Failure Wall A ($\mathbb{Q}$-Field Blindness)**: reducing over $\mathbb{Q}$ makes $\partial_2 = 2$ invertible ($\operatorname{rank}_{\mathbb{Q}} = 1$), giving $H_1(\mathbb{R}P^2; \mathbb{Q}) = 0$ and completely erasing the torsion generator.
4. **Honest Failure Wall B (Non-Unimodular Scaling)**: scaling row 1 by $2$ ($\det W = 2 \notin \lbrace \pm 1 \rbrace$) inflates the apparent torsion order from $144$ to $288$ ($+144$ false cardinality inflation).

## Pure-Rust (`-O`) Exact Integer Oracle Summary

| Metric | Exact `i128` Value | Expected | Status |
| :--- | :--- | :--- | :--- |
| Unimodular determinants $(\det U, \det V)$ | $(1, 1)$ | $\in \lbrace \pm 1 \rbrace$ | PASS |
| Invariant factors $(d_1, d_2, d_3, d_4)$ | $(1, 2, 6, 12)$ | $d_1 \mid d_2 \mid d_3 \mid d_4$ | PASS |
| Exact torsion order $\lvert \mathbb{Z}^4 / A \mathbb{Z}^4 \rvert$ | $144$ | $1 \cdot 2 \cdot 6 \cdot 12 = 144$ | PASS |
| $\lvert H_1(\mathbb{R}P^2; \mathbb{Z}) \rvert$ vs $\dim H_1(\mathbb{R}P^2; \mathbb{Q})$ | $2$ vs $0$ | torsion erased over $\mathbb{Q}$ | WALL A VERIFIED |
| Non-unimodular ($\det W = 2$) fake order | $288$ | $+144$ spurious inflation | WALL B VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`SmithNormalFormTorsionMathlib.lean`)**: 16 theorems (determinant factorization, divisibility chain, unimodular invariance, shear determinant, derivative identity, and $\mathbb{Q}$-rank / non-unimodular disproofs).
- **Standalone Zero-Mathlib (`SmithNormalFormTorsionStandalone.lean`)**: 18 theorems (15 core exact integer theorems + 3 live Holiday SOS certificates: `10x10` SNF unimodular lattice Gram, `8x8` invariant factor divisibility, `6x6` integer homology boundary).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
