# GKSL / Lindblad Markovian Qubit Master Equation, CPTP $T_2 \le 2 T_1$ & Non-CPTP Wall

## 1. Domain & Frontier Problem
Open quantum Markovian evolution of a density matrix $\rho(t)$ is completely positive and trace preserving (CPTP) if and only if its generator takes the Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) form with nonnegative Kossakowski jump rates $\gamma, \gamma_\phi \ge 0$:

$$
\frac{d\rho}{dt} = \gamma\left(\sigma_- \rho \sigma_+ - \frac{1}{2}\lbrace \sigma_+ \sigma_-, \rho \rbrace\right) + \frac{\gamma_\phi}{2}\left(\sigma_z \rho \sigma_z - \rho\right).
$$

This enforces exact trace conservation $\operatorname{Tr}\rho(t) \equiv 1$, eigenvalue positivity $\lambda_{\min}(\rho) \ge 0$, purity containment $1/2 \le \operatorname{Tr}(\rho^2) \le 1$, and the fundamental decoherence inequality $T_2^{-1} = \frac{1}{2} T_1^{-1} + \gamma_\phi \implies T_2 \le 2 T_1$. Violating $\gamma_\phi \ge 0$ breaks complete positivity, inflating purity above $1$ and driving $\lambda_{\min}(\rho) < 0$.

## 2. Exact Pure-Rust Numerical Oracle (`lindblad_gksl_open_quantum_oracle.rs`)
- **Valid GKSL Qubit ($\gamma = 0.5, \gamma_\phi = 0.25 \implies T_1 = T_2 = 2.0 \le 2 T_1 = 4.0$):** RK4 evolution from pure tilted state $(p_0 = 3/4, p_1 = 1/4, c = \sqrt{3}/4)$ achieves `max_tr_err = 1.554e-15`, `rk4_err = 8.954e-14`, `min_eig = 0.001871 >= 0`, `purity = 0.651184 <= 1`.
- **Honest Failure Wall (Non-CPTP Negative Dephasing $\gamma_\phi = -0.5 < 0$):** Effective coherence rate flips to $+0.25 > 0$, exploding purity to `2.058929 > 1.0` and driving the smallest eigenvalue to `-0.382873 < 0` (unphysical density matrix).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayLindbladGkslOpenQuantumMaster.lean`):** 16 machine-checked theorems including the exact proof that $\operatorname{Tr}\rho = 1 \land \det\rho \ge 0 \implies 1/2 \le \operatorname{Tr}(\rho^2) \le 1$ and the non-CPTP violation wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayLindbladGkslOpenQuantumVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
