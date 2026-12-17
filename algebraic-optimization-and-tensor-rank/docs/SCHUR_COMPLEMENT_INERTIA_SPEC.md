# Schur Complement Determinant, PSD Equivalence & Indefinite Block Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `11` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For a symmetric block matrix $`M = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}`$ with invertible $A$, the Schur complement $S = D - B^\top A^{-1} B$ satisfies exact determinant factorization and SPD equivalence:

$$
\det(M) = \det(A)\,\det(S), \qquad M \succ 0 \iff \bigl(A \succ 0 \;\land\; S \succ 0\bigr).
$$

## Verified Numerical Oracle & Failure-Wall Results

- **6x6 SPD Block Sweep (`50` random matrices):** `max_rel_det_err = 1.287e-15`, `0/50` SPD equivalence violations.
- **Indefinite Block Failure-Wall ($A = D = I_2, B = 2 I_2$):** Both diagonal blocks are SPD and $\det(M) = +9 > 0$, YET $S = -3 I_2 \prec 0$ makes $M$ indefinite with explicit negative witness $x^\top M x = -2.0 < 0$.
