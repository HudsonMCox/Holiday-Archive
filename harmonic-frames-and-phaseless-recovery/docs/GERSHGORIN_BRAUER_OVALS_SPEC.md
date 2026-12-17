# Gershgorin Circles, Brauer Cassini Ovals & Levy-Desplanques Singularity Wall

## 1. Domain & Governing Mathematics

For any matrix $A \in \mathbb{R}^{n \times n}$ with deleted row sums $R_i = \sum_{j \ne i} \lvert a_{ij} \rvert$, every eigenvalue $\lambda \in \sigma(A)$ lies inside the union of Gershgorin disks $\lvert \lambda - a_{ii} \rvert \le R_i$ and inside the strictly tighter union of Brauer Cassini ovals:

$$
\lvert \lambda - a_{ii} \rvert \cdot \lvert \lambda - a_{jj} \rvert \le R_i R_j \qquad (i \ne j).
$$

Whenever $A$ is strictly diagonally dominant ($\lvert a_{ii} \rvert > R_i$ for all $i$), $0$ is strictly excluded from every Gershgorin disk, proving the Levy-Desplanques nonsingularity theorem (and positive definiteness when symmetric with $a_{ii} > 0$). Relaxing strict inequality to weak dominance ($\lvert a_{ii} \rvert = R_i$, e.g., the $C_4$ graph Laplacian) admits an exact zero eigenvalue.

## 2. Pure-Rust Numerical Oracle & Honest Weak-DD Singularity Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| SDD $6 \times 6$ Spectrum | Gershgorin & Brauer violations / lower bounds | $0$ / $0$ viol; $\lambda_{\min} = 5.4147 \ge \text{Brauer } 3.9324 > \text{Gershgorin } 3.1000$ |
| $200$ Random SDD $5 \times 5$ Matrices | Levy-Desplanques non-SPD/singular violations | $0 / 200$ ($0\%$) |
| Honest Weak-DD Wall ($C_4$ Graph Laplacian) | Margin $\lvert a_{ii} \rvert - R_i = 0$ & $\lambda_{\min}$ | $\lambda_{\min} = 2.22 \times 10^{-16}$ (exact singular kernel!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayGershgorinBrauerOvalsMaster.lean`):** Machine-checked proofs of Gershgorin lower bounds, Brauer-subset-of-Gershgorin inclusion, $2 \times 2$ SDD determinant and quadratic form positivity, and $C_4$-Laplacian refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayGershgorinBrauerOvalsVerified.lean`):** Kernel-checked integer spectral-localization theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
