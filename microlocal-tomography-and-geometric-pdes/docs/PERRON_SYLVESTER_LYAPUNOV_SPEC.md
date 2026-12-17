# Continuous-Time Lyapunov Matrix Equation, Integral SPD & Center-Resonance Wall

## 1. Domain & Frontier Problem
For a Hurwitz-stable linear system $\dot{x} = A x$ ($\operatorname{Re}\lambda_i(A) < 0$), the continuous-time Lyapunov equation $A^\top P + P A = -Q$ ($Q \succ 0$) admits a unique symmetric positive-definite solution certifying strict quadratic energy dissipation $\frac{d}{dt}(x^\top P x) = -x^\top Q x < 0$:

$$
P = \int_0^\infty e^{A^\top t} Q e^{A t}\,dt \succ 0.
$$

When $A$ possesses resonant eigenvalues satisfying $\lambda_i + \lambda_j = 0$ (such as an undamped center $\lambda = \pm i$), the Kronecker Lyapunov operator $I \otimes A^\top + A^\top \otimes I$ becomes strictly singular and no SPD Lyapunov certificate exists.

## 2. Exact Pure-Rust Numerical Oracle (`sylvester_lyapunov_eq_oracle.rs`)
- **Hurwitz Damped Oscillator $`A = \begin{pmatrix} 0 & 1 \\ -2 & -3 \end{pmatrix}`$ ($\lambda = -1, -2$), $Q = I_2$:** Exact SPD solution $`P = \begin{pmatrix} 5/4 & 1/4 \\ 1/4 & 1/4 \end{pmatrix}`$ ($\det P = 1/4 > 0$, `alg_res = 0.000e0`), matching 20,000-panel Simpson quadrature of $\int_0^\infty e^{A^\top t} e^{A t}\,dt$ to `quad_err = 9.586e-13`.
- **Honest Failure Wall (Undamped Center $`A_0 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}`$, $\lambda = \pm i$):** $\operatorname{Tr}(A_0^\top P + P A_0) \equiv 0 \ne -2 = \operatorname{Tr}(-I_2)$, $\det(L_0) = 0$, and Frobenius residual is strictly bounded below by $\sqrt{2} = 1.414214$ for EVERY symmetric $P$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayPerronSylvesterLyapunovMaster.lean`):** 16 machine-checked theorems including exact quadratic energy dissipation `ly_energy_decay_exact`, complete impossibility proof `ly_wall_center_no_solution`, and universal Frobenius lower bound `2 <= ||A_0^T P + P A_0 + I||_F^2` (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayPerronSylvesterLyapunovVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
