# Bell–CHSH Local Hidden-Variable Bound, Quantum Tsirelson Ceiling & PR-Box Wall

## 1. Domain & Frontier Problem
The Clauser–Horne–Shimony–Holt (CHSH) Bell functional $S = \langle A_0 B_0 \rangle + \langle A_0 B_1 \rangle + \langle A_1 B_0 \rangle - \langle A_1 B_1 \rangle$ separates three fundamental physical theories in a sharp algebraic hierarchy:

$$
\underbrace{\lvert S_{\mathrm{LHV}} \rvert \le 2}_{\text{Classical Local Realism}} < \underbrace{\lvert S_Q \rvert \le 2\sqrt{2}}_{\text{Quantum Tsirelson Bound}} < \underbrace{\lvert S_{\mathrm{PR}} \rvert = 4}_{\text{No-Signaling PR Box}}.
$$

For every classical $\pm 1$ assignment, $S^2 \equiv 4$ identically; in quantum mechanics, the singlet state $\lvert \Psi^- \rangle$ saturates $2\sqrt{2}$ with Bell-operator SOS certificate $2\sqrt{2}\,I - \mathcal{B} \succeq 0$ and $\operatorname{Tr}(\mathcal{B}^2) = 16$; while the Popescu–Rohrlich (PR) no-signaling box achieves $S_{\mathrm{PR}} = 4$, exceeding Tsirelson by $+41.421\%$.

## 2. Exact Pure-Rust Numerical Oracle (`tsirelson_chsh_bell_oracle.rs`)
- **Classical LHV Enumeration:** Exhaustive check over all $2^4 = 16$ deterministic assignments confirms $\max \lvert S \rvert = 2$ (`0/16` violations).
- **Quantum Singlet & Bell Operator:** Optimal angles $(0, \pi/2, \pi/4, -\pi/4)$ saturate $\lvert S_Q \rvert = 2\sqrt{2} = 2.828427124746$ (`err = 0.000e0`) with $\operatorname{Tr}(\mathcal{B}^2) = 16.0$ (`err = 3.553e-15`).
- **Honest Failure Wall (Super-Quantum PR Box):** $S_{\mathrm{PR}} = 4.0$ exceeds $2\sqrt{2}$ by `1.171573` (`+41.421%`).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayTsirelsonChshBellBoundMaster.lean`):** 16 machine-checked theorems including the exact universal proof of `chsh_lhv_abs_le_two`, the Tsirelson SOS upper bound `chsh_sos_scalar_upper`, and the PR-box super-quantum wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayTsirelsonChshBellBoundVerified.lean`):** 18 theorems (15 algebraic invariants including exact `S^2 = 4` for all $\pm 1$ assignments + 3 Holiday Mode-1 SOS PSD certificates).
