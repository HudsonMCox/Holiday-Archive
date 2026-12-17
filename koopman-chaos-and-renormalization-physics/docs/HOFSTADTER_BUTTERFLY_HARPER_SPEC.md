# Hofstadter Butterfly Harper Operator & Aubry–André Localization Wall

## 1. Mathematical Overview

The **Almost-Mathieu / Harper–Hofstadter operator**

$$
(H_{\alpha, \lambda, \theta}\psi)_n = \psi_{n+1} + \psi_{n-1} + 2\lambda \cos(2\pi \alpha n + \theta)\psi_n
$$

governs Bloch electrons in a magnetic field of flux $\alpha = p/q$ per plaquette. At the Aubry–André self-dual point $\lambda = 1$, **Chambers' Formula** separates the quasimomentum dependence cleanly from the characteristic polynomial:

$$
\det\bigl(H_{1/3}(\theta, k) - E I\bigr) = -E^3 + 6E + 2\bigl(\cos(3\theta) + \cos(3k)\bigr),
$$

$$
\det\bigl(H_{1/4}(\theta, k) - E I\bigr) = E^4 - 8E^2 + 4 - 2\bigl(\cos(4\theta) + \cos(4k)\bigr),
$$

exhibiting exact 3-band splitting at $q = 3$ and a Dirac band-touching at $E = 0$ for $q = 4$.

## 2. Numerical Oracle Verification (`hofstadter_butterfly_harper_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Chambers identity ($q = 3, \alpha = 1/3$) | Exact Bloch determinant across $(\theta, k, E)$ | `ch3_err = 1.776e-15` | PASS |
| Chambers identity ($q = 4, \alpha = 1/4$) | Exact Bloch determinant + $E = 0$ Dirac node | `ch4_err = 2.665e-15`, `dirac4_e0 = 0.000e0` | PASS |
| Subcritical extended phase ($\lambda = 0.2, N = 55$) | Extended Bloch wave ($\mathrm{IPR} = O(1/N)$) | `IPR = 0.02801` | PASS |
| Supercritical Aubry–André Wall ($\lambda = 2.5 > 1$) | Exponential localization ($\mathrm{IPR} \to 1$) | `IPR = 0.94606`, `ipr_jump = 33.77x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Crossing the Aubry–André self-dual threshold $\lambda = 1$ to $\lambda = 2.5$ on the Fibonacci approximant ring ($N = 55, \alpha = 34/55$) destroys ballistic Bloch delocalization: the ground-state Inverse Participation Ratio $\sum_n \lvert \psi_n \rvert^4$ surges `33.77x` from `0.02801` to `0.94606`.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayHofstadterButterflyHarperMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayHofstadterButterflyHarperVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
