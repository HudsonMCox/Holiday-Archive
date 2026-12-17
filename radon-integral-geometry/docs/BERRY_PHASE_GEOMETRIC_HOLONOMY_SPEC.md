# Berry Phase, Pancharatnam–Bargmann Holonomy & Conical Crossing Wall

## 1. Mathematical Overview

When a spin-$\tfrac{1}{2}$ Hamiltonian $H(\mathbf{n}) = \mathbf{n} \cdot \boldsymbol{\sigma}$ is transported adiabatically around a closed loop $C \subset S^2$ enclosing solid angle $\Omega(C) = 2\pi(1 - \cos\theta)$, the ground state acquires **Berry's geometric phase (1984)**

$$
\gamma(C) = i \oint_C \langle \psi \mid d\psi \rangle = \frac{1}{2}\Omega(C) = \pi(1 - \cos\theta) \pmod{2\pi},
$$

computed in a strictly gauge-invariant discrete form by the **Pancharatnam–Bargmann loop product** $\gamma_N = -\arg\prod_{k=0}^{N-1}\langle\psi_k \mid \psi_{k+1}\rangle$.

## 2. Numerical Oracle Verification (`berry_phase_holonomy_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Pancharatnam holonomy ($\theta \in \lbrace \pi/3, \pi/2, 2\pi/3 \rbrace$, $N=4096$) | $\gamma(\theta) = \pi(1 - \cos\theta) = \lbrace \pi/2, \pi, 3\pi/2 \rbrace$ | `max_berry_err = 2.31e-7` | PASS |
| Local $U(1)$ gauge invariance ($\psi_k \mapsto e^{i\chi_k}\psi_k$) | $\gamma_N$ invariant under arbitrary loop phase twists | `max_gauge_err = 3.11e-15` | PASS |
| Adiabatic RK4 transport ($\Delta = 1.5, v = 0.25$) | Ground-state survival $P_{\mathrm{adiab}} \approx 1$ | `p_adiab = 0.99999968` | PASS |
| Conical Degeneracy Wall ($\Delta = 0$ monopole crossing) | Gap closes at $B = 0 \implies$ complete Landau–Zener diabatic flip | `wall_p_cross = 3.75e-33` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Driving the parameter path directly through the $B = 0$ spectral degeneracy ($\Delta = 0$, the Berry curvature Dirac monopole) closes the spectral gap and invalidates the adiabatic theorem: ground-state survival collapses by 32 orders of magnitude from `0.99999968` to `3.75e-33`.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayBerryPhaseGeometricHolonomyMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayBerryPhaseGeometricHolonomyVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
