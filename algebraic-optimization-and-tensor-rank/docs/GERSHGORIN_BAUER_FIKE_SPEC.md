# Bauer–Fike Eigenvalue Perturbation Theorem & Defective Jordan Block $J_6$ $\varepsilon^{1/6}$ Wall

## 1. Domain & Frontier Problem
For any diagonalizable matrix $A = V \Lambda V^{-1}$ perturbed to $A + E$, the Bauer–Fike theorem bounds every perturbed eigenvalue $\mu$ by the eigenvector condition number $\kappa_2(V) = \lVert V \rVert_2 \lVert V^{-1} \rVert_2$:

$$
\min_{i} \lvert \mu - \lambda_i \rvert \le \kappa_2(V)\,\lVert E \rVert_2.
$$

Normal matrices have $\kappa_2(V) = 1$ (unconditional Lipschitz stability), non-normal shears amplify shifts proportionally to $\kappa_2(V)$, and defective Jordan blocks $J_n$ ($\kappa_2(V) = \infty$) break Lipschitz stability completely, exploding eigenvalues as $\varepsilon^{1/n}$.

## 2. Exact Pure-Rust Numerical Oracle (`bauer_fike_nonnormal_oracle.rs`)
- **Normal Matrix ($\kappa = 1$, $\varepsilon = 10^{-4}$):** Eigenvalue shift `2.000e-9 <= 1.0e-4` (`ratio = 2.0e-5`).
- **Non-Normal Shear ($`A = \begin{pmatrix} 2 & 3 \\ 0 & 1 \end{pmatrix}, \kappa_2(V) = 10.9083`$):** Shift `2.9991e-4` beats $\varepsilon$ by `3.00x` while respecting Bauer–Fike `<= 1.0908e-3`.
- **Honest Failure Wall (Defective $6\times 6$ Jordan Block $J_6$, $\varepsilon = 10^{-6}$):** A single corner perturbation $E_{6,1} = 10^{-6}$ explodes all 6 eigenvalues from $0$ to $\lvert \lambda_k \rvert = (10^{-6})^{1/6} = 0.1$ (`char_err = 1.296e-21`) — a **`100,000x` spectral amplification**!

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayGershgorinBauerFikeSpecMaster.lean`):** 16 machine-checked theorems including Bauer–Fike monotonicity, shear characteristic polynomial, and $r^6 < r$ Puiseux root amplification (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayGershgorinBauerFikeSpecVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
