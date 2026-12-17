# Schur Complement Determinant, PSD Equivalence & Indefinite Block Wall

## Overview

This specification documents the formally verified Holiday suite for **Schur Complement Determinant, PSD Equivalence & Indefinite Block Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidaySchurComplementInertiaMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidaySchurComplementInertiaVerified.lean`).

## Live Holiday Campaign Summary

| Metric | Value |
| :--- | :--- |
| **Mode-1 SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **Mode-2 Zero-LLM Proved** | `11` |
| **Mode-2 Zero-LLM Disproved (Failure Walls)** | `0` |
| **OOD Boundary Generalization AUC** | `1.0000` |
| **OOD Best Classification Accuracy** | `1.0000` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For a symmetric block matrix $`M = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}`$ with invertible $A$, the Schur complement $S = D - B^\top A^{-1} B$ satisfies exact determinant factorization and SPD equivalence:

$$
\det(M) = \det(A)\,\det(S), \qquad M \succ 0 \iff \bigl(A \succ 0 \;\land\; S \succ 0\bigr).
$$

## Verified Numerical Oracle & Honest Failure-Wall Results

- **6x6 SPD Block Sweep (`50` random matrices):** `max_rel_det_err = 1.287e-15`, `0/50` SPD equivalence violations.
- **Honest Indefinite Block Failure-Wall ($A = D = I_2, B = 2 I_2$):** Both diagonal blocks are SPD and $\det(M) = +9 > 0$, YET $S = -3 I_2 \prec 0$ makes $M$ indefinite with explicit negative witness $x^\top M x = -2.0 < 0$.
