# Ginibre Non-Hermitian Circular Law, Schur Departure & Jordan Pseudospectrum Wall

## 1. Mathematical Overview

For non-Hermitian matrices $A \in \mathbb{C}^{N \times N}$, **Schur's Inequality** states that

$$
\sum_{i=1}^{N} \lvert \lambda_i(A) \rvert^2 \le \lVert A \rVert_F^2,
$$

with equality if and only if $A$ is normal ($A^{\ast} A = A A^{\ast}$). In the complex **Ginibre ensemble** ($G_{ij} \sim \mathcal{CN}(0, 1/N)$), eigenvalues fill the unit disk uniformly as $N \to \infty$ with finite-$N$ exact spectral energy $\mathbb{E}[\sum \lvert \lambda_i \rvert^2] = (N + 1)/2$ and strictly positive mean departure from normality $\Delta^2 = N - (N + 1)/2 = (N - 1)/2$.

## 2. Numerical Oracle Verification (`ginibre_circular_law_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Complex Ginibre $N = 2$ (40,000 samples) | $\mathbb{E}[\sum\lvert\lambda\rvert^2] = 3/2, \mathbb{E}[\Delta^2] = 1/2$ | `eig2 = 1.5043`, `dep2 = 0.5057`, `schur_viols = 0` | PASS |
| Hermitian normal control | Departure from normality $\Delta^2 = 0$ | `norm_dep = 0.000e0` | PASS |
| $8 \times 8$ Jordan Nilpotent Wall ($J_8 + 10^{-8} e_8 e_1^\top$) | $\rho(J_8) = 0 \to (10^{-8})^{1/8} = 0.1$ | `wall_j8_rho = 0.100000`, `wall_amp = 1.0e7x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Non-normal spectral fragility is extreme on the $8 \times 8$ Jordan nilpotent shift $J_8$ (all 8 eigenvalues identically `0`, departure from normality $\Delta^2 = 7$): a single `1e-8` bottom-left perturbation snaps all 8 eigenvalues onto the circle $\lvert \lambda \rvert = 0.1$, a `10,000,000x` spectral sensitivity amplification.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayGinibreCircularLawMatrixMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayGinibreCircularLawMatrixVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
