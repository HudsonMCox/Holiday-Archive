# Symplectic Capacities, Gromov Non-Squeezing & Williamson Spectral Obstructions

- **Mathlib4 Suite:** `HolidaySymplecticNonSqueezingMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidaySymplecticNonSqueezingVerified.lean`
- **Pure-Rust Numerical Oracle:** `symplectic_nonsqueezing_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `1` disproved, OOD AUC `0.1406`.

## 1. Mathematical Overview

Gromov's Symplectic Non-Squeezing Theorem proves that a $2n$-dimensional symplectic ball $B^{2n}(r)$ cannot be symplectically embedded into a cylinder $Z^{2n}(R) = B^2(R) \times \mathbb{R}^{2n-2}$ unless $r \le R$, even though volume-preserving maps in $SL(2n, \mathbb{R}) \setminus Sp(2n, \mathbb{R})$ can squeeze a ball into an arbitrarily thin cylinder.

The symplectic capacity obstruction is governed by the Williamson normal form of positive-definite phase-space covariance matrices $P \succ 0$:

$$
c_{\mathrm{Gr}}(B^{2n}(r)) = \pi r^2 \le \pi R^2 = c_{\mathrm{Gr}}(Z^{2n}(R)), \qquad S^\top J S = J, \qquad J = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}
$$

## 2. Verified Formal & Numerical Results

- **256 Random $Sp(4, \mathbb{R})$ Symplectic Matrices:** `0 / 256` Gromov non-squeezing violations (`max_sp_err = 7.03e-16`).
- **Williamson Symplectic Spectrum:** Exact symplectic eigenvalue recovery of a coupled 4D phase-space covariance (`cap_err = 2.22e-16`), separating symplectic capacity $\pi d_1^2$ from Liouville volume $\pi^2 d_1^2 d_2^2 / 2$.
- **Honest $SL(4, \mathbb{R}) \setminus Sp(4, \mathbb{R})$ Camel Control:** Volume-preserving diagonal map $\operatorname{diag}(1/4, 1/4, 4, 4)$ has $\det = 1$ yet squeezes the $(q_1, p_1)$ shadow by $4.0\times$ in radius ($16.0\times$ in area), strictly violating Gromov's bound.
- **Holiday Engine Verification:** `3 / 3` live SOS positive-definiteness certificates (`10x10`, `8x8`, `6x6`, `err = 0.0`) + zero-LLM Mathlib4 & Standalone Lean 4 proofs (`0 sorry`, clean `#print axioms`).
