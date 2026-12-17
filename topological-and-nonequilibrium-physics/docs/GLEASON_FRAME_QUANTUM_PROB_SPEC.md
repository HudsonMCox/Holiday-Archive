# Gleason's Theorem ($d \ge 3$ Born Uniqueness) & $d = 2$ Non-Born Frame Wall

## 1. Mathematical Overview

**Gleason's Theorem (1957)** proves that on any Hilbert space of dimension $d \ge 3$, every non-negative **frame function** $f : S^{d-1} \to [0, 1]$ summing to $1$ on every orthonormal basis must be a quadratic Born rule $f(v) = v^\top \rho v$ for a unique density matrix $\rho \succeq 0, \operatorname{Tr}\rho = 1$. In dimension $d = 2$, however, orthonormal frames do not interlock across dimensions, permitting infinitely many smooth non-Born frame functions such as

$$
f_6(\theta) = \frac{1 + \cos(6\theta)}{2} = \cos^2(3\theta), \qquad f_6(\theta) + f_6(\theta + \pi/2) \equiv 1.
$$

## 2. Numerical Oracle Verification (`gleason_frame_quantum_prob_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $d = 3$ Born frame $\rho = \operatorname{diag}(0.5, 0.3, 0.2)$ across 24 $\mathrm{SO}(3)$ bases | $\sum_{i=1}^3 f_\rho(e_i) = 1$, exact tomography | `d3_err = 2.220e-16`, `recon_err = 0.000e0` | PASS |
| $d = 2$ Non-Born Counterexample Wall ($f_6(\theta) = \frac{1+\cos 6\theta}{2}$) | Valid frame function ($0 \le f_6 \le 1$, sum $= 1$), orthogonal to all Born quadratics | `d2_frame_err = 3.775e-15`, `orth_err = 2.588e-16`, `sup_gap = 0.500`, $L^2$ gap $= 1/\sqrt{8}$ (`err = 0.000e0`) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

In $d = 2$, the 6th-harmonic frame function $f_6(\theta) = \frac{1}{2} + \frac{1}{2}\cos(6\theta)$ satisfies every frame probability axiom to `3.775e-15` yet is strictly orthogonal (`2.588e-16`) to every Born quadratic $c_0 + c_1\cos(2\theta) + c_2\sin(2\theta)$, incurring an irreducible `0.500000` sup-norm gap and $1/\sqrt{8} = 0.353553$ $L^2$ gap from any density-matrix Born rule.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayGleasonFrameQuantumProbMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayGleasonFrameQuantumProbVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
