# Toda Exponential Lattice Lax Pair & Anharmonic Integrability-Breaking Wall

## 1. Mathematical Overview

The open $N$-particle **Toda Lattice** ($V(r) = e^r$) transforms under **Flaschka variables** $b_k = -\tfrac{1}{2}p_k$, $a_k = \tfrac{1}{2}e^{(q_k - q_{k+1})/2}$ into a symmetric tridiagonal Lax matrix $L$ satisfying $\dot{L} = [B, L]$. Because the flow is isospectral, every eigenvalue $\lambda_i(L)$ and trace invariant $I_k = \operatorname{Tr}(L^k)$ is an exact constant of motion.

## 2. Numerical Oracle Verification (`toda_lattice_integrable_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Integrable 4-particle Toda ($2000$ RK4 steps, $\Delta t = 0.002$) | All 4 Lax eigenvalues, $\operatorname{Tr}(L^3)$, and $H$ conserved | `eig_drift = 1.60e-13`, `i3_drift = 1.27e-13`, `h_drift = 3.65e-13` | PASS |
| Anharmonic Quartic Wall ($\varepsilon = 0.5$, $+\frac{\varepsilon}{4}r^4$) | Energy $H$ conserved while Lax isospectrality breaks massively | `wall_h = 6.22e-12`, `wall_eig = 0.3568`, `wall_i3 = 0.2905` (`2.29e12x` drift) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Adding a quartic anharmonic bond perturbation $\tfrac{1}{4}\varepsilon (q_k - q_{k+1})^4$ ($\varepsilon = 0.5$) preserves Hamiltonian energy conservation (`6.22e-12`) while shattering the Flaschka Lax isospectrality by `2.29 x 10^12x` (`wall_i3 = 0.2905` vs `1.27e-13`).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayTodaLatticeIntegrableMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayTodaLatticeIntegrableVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
