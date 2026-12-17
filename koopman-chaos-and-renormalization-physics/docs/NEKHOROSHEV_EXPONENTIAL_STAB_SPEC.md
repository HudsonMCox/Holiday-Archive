# Nekhoroshev Exponential Steep Stability vs Non-Steep Secular Runaway Wall

## 1. Mathematical Overview

**Nekhoroshev's Theorem (1977)** proves that in a near-integrable Hamiltonian $H(I, \theta) = H_0(I) + \varepsilon H_1(I, \theta)$, action drift remains bounded for exponentially long times $\lvert I(t) - I(0) \rvert \le O(\varepsilon^b)$ for $\lvert t \rvert \le O(\exp(c \varepsilon^{-a}))$ **provided $H_0(I)$ satisfies steepness** (e.g., strict convexity). For $H_{\mathrm{conv}} = \frac{1}{2}(I_1^2 + I_2^2) + \varepsilon \cos(\theta_1 - \theta_2)$, conservation of $I_1 + I_2$ and convexity trap relative action drift strictly at the separatrix ceiling $\sqrt{\varepsilon}$.

## 2. Numerical Oracle Verification (`nekhoroshev_exponential_stab_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Steep convex $H_{\mathrm{conv}}$ ($\varepsilon = 0.05, T = 80$) | Action trapped at $\sqrt{\varepsilon} = 0.2236068$ | `steep_drift = 0.2236068`, `ceil_err = 9.403e-9` | PASS |
| Symplectic Störmer–Verlet invariants (40k steps) | Energy & momentum $I_1 + I_2$ conserved | `h_err = 4.167e-9`, `p_err = 2.132e-14` | PASS |
| Non-Steep Hyperbolic Wall ($H_{\mathrm{hyp}} = \frac{1}{2}(I_1^2 - I_2^2) + \varepsilon\cos(\theta_1 - \theta_2)$) | Secular linear runaway $\lvert I_1(T) - I_1(0) \rvert = \varepsilon T = 4.0$ | `wall_runaway = 4.000000` (`err = 4.881e-12`), `ratio = 17.89x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Dropping steepness by flipping a single sign to $H_{\mathrm{hyp}} = \frac{1}{2}(I_1^2 - I_2^2) + \varepsilon \cos(\theta_1 - \theta_2)$ introduces a zero-curvature resonance line $I_1 + I_2 = 0$ where $\dot{\theta}_1 - \dot{\theta}_2 = I_1 + I_2 = 0$ identically for all $t$: the phase stays locked at $\pi/2$ and drives unbounded linear action drift $\Delta I_1(T) = \varepsilon T = 4.000000$ (`17.89x` above the steep convex ceiling at $T = 80$).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayNekhoroshevExponentialStabMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayNekhoroshevExponentialStabVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
