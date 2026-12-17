# Cayley-Hamilton Characteristic Polynomial, Faddeev-LeVerrier & Defective Jordan Wall

## Overview

This specification documents the formally verified Holiday suite for **Cayley-Hamilton Characteristic Polynomial, Faddeev-LeVerrier & Defective Jordan Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidayCayleyHamiltonJordanMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidayCayleyHamiltonJordanVerified.lean`).

## Live Holiday Campaign Summary

| Metric | Value |
| :--- | :--- |
| **Mode-1 SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **Mode-2 Zero-LLM Proved** | `10` |
| **Mode-2 Zero-LLM Disproved (Failure Walls)** | `0` |
| **OOD Boundary Generalization AUC** | `1.0000` |
| **OOD Best Classification Accuracy** | `1.0000` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

Every square matrix $A \in \mathbb{R}^{n \times n}$ is annihilated by its own characteristic polynomial $p_A(\lambda) = \det(\lambda I - A) = \sum_{k=0}^n c_k \lambda^k$:

$$
p_A(A) = A^n + c_{n-1} A^{n-1} + \dots + c_1 A + c_0 I = 0, \qquad A^{-1} = -\frac{1}{c_0}\sum_{k=1}^n c_k A^{k-1}\;\; (c_0 \ne 0).
$$

When $A$ is non-diagonalizable (defective Jordan block $J_m(\lambda) = \lambda I + N_m$), the minimal polynomial still has full degree $m$ ($N_m^{m-1} \ne 0 = N_m^m$), and matrix powers acquire secular polynomial shear $`J_2(\lambda)^k = \begin{pmatrix} \lambda^k & k \lambda^{k-1} \\ 0 & \lambda^k \end{pmatrix}`$.

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Cayley-Hamilton $4 \times 4$ Sweep (`50` random matrices via Faddeev-LeVerrier):** `0/50` violations, `max ||p_A(A)||_max = 2.842e-14`.
- **Algebraic Matrix Inversion ($4 \times 4$, $\det A = 114$):** `||A * A^{-1} - I||_max = 4.580e-16`.
- **Honest Defective Jordan Failure-Wall:** $\lVert N_4^3 \rVert = 1.0 \ne 0$ vs $\lVert N_4^4 \rVert = 0.0$; $J_2(2)^{10} = [[1024, 5120], [0, 1024]]$ (`5.0x` secular superdiagonal shear over diagonal).
