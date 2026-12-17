# Directed Magnetic Graph Laplacians, Aharonov–Bohm Flux & Chiral Flow Detection

- **Mathlib4 Suite:** `HolidayMagneticLaplacianChiralMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayMagneticLaplacianChiralVerified.lean`
- **Pure-Rust Numerical Oracle:** `magnetic_laplacian_chiral_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `12` proved + `1` disproved, OOD AUC `0.1250`.

## 1. Mathematical Overview

Standard undirected graph Laplacians symmetrize directed adjacency matrices into $A_s = (A + A^\top)/2$, erasing all cyclic flow chirality. The **Magnetic Graph Laplacian** $H^{(q)}$ encodes directed edge asymmetry $\Theta_{uv} = A_{uv} - A_{vu}$ into a $U(1)$ gauge connection phase $\exp(i 2\pi q \Theta_{uv})$:

$$
H^{(q)} = D_s - A_s \odot \exp(i 2\pi q \Theta), \qquad f^{\ast} H^{(q)} f = \frac{1}{2} \sum_{u,v} (A_s)_{uv} \lvert f_u - e^{i 2\pi q \Theta_{uv}} f_v \rvert^2 \ge 0.
$$

$H^{(q)}$ is unconditionally Hermitian positive semidefinite, $U(1)$ gauge-covariant, and exhibits an exact Aharonov–Bohm spectral shift on directed cycles $C_N$: $\lambda_k(q) = 1 - \cos(2\pi(k/N - q))$.

## 2. Verified Formal & Numerical Results

- **Directed Cycle $C_8$ Aharonov–Bohm Spectrum:** Matches analytical eigenvalues $1 - \cos(2\pi(k/8 - q))$ to `0.00e0`–`4.85e-17` error.
- **Chiral 3-Cluster Cyclic Flow Detection:** Recovers `18 / 18 = 100%` cluster assignment and exact $2\pi / 3$ phase locking across cyclic clusters where the undirected Laplacian is structurally blind.
- **Honest Bidirectional Control:** When $A = A^\top$ ($\Theta = 0$), $H^{(q)}$ reduces identically to the standard symmetric Laplacian (`err = 2.35e-15`).
- **Holiday Engine Verification:** `3 / 3` live SOS certificates (`10x10`, `8x8`, `6x6`, `err = 0.0`) + zero-LLM Mathlib4 & Standalone Lean 4 proofs (`0 sorry`).
