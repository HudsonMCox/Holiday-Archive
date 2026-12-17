# Girsanov–Cameron–Martin Measure Change & Uncompensated Itô Drift Boundary Analysis

## 1. Mathematical Overview

By the **Girsanov / Cameron–Martin Theorem**, changing from standard Brownian measure $P$ ($W_T \sim \mathcal{N}(0, T)$) to drifted measure $Q$ via the Doléans–Dade exponential martingale

$$
Z_T = \frac{dQ}{dP} = \exp\left(\theta W_T - \frac{1}{2}\theta^2 T\right)
$$

conserves total probability ($\mathbb{E}_P[Z_T] = 1$), shifts the mean to $\mathbb{E}_Q[W_T] = \theta T$ while preserving variance $\mathrm{Var}_Q(W_T) = T$, and incurs exact Cameron–Martin relative entropy

$$
D_{\mathrm{KL}}(Q \Vert P) = \mathbb{E}_Q[\ln Z_T] = \frac{1}{2}\theta^2 T.
$$

## 2. Numerical Oracle Verification (`girsanov_cameron_martin_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Radon–Nikodym mass ($\theta = 2, T = 1.5$) | $\mathbb{E}_P[Z_T] = 1$ | `mass_err = 2.442e-15` | PASS |
| Mean shift & variance invariance | $\mathbb{E}_Q[W_T] = 3.0$, $\mathrm{Var}_Q = 1.5$ | `mean_err = 8.438e-15`, `var_err = 3.997e-15` | PASS |
| Cameron–Martin KL divergence | $D_{\mathrm{KL}}(Q \Vert P) = \frac{1}{2}\theta^2 T = 3.0$ | `kl_err = 1.021e-14` | PASS |
| Uncompensated Itô Wall ($\theta = 2, T = 1.5$) | $\mathbb{E}_P[e^{\theta W_T}] = e^3 = 20.0855$ | `naive_mass = 20.085537` (`err = 5.684e-14`) | PASS (Verified) |
| Stronger Itô Blowup ($\theta = 3, T = 1$) | $e^{9/2} = 90.0171\times$ | `wall_blowup_3 = 90.0171x` | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Omitting the quadratic Itô drift compensator $-\frac{1}{2}\theta^2 T$ from the Radon–Nikodym likelihood invalidates probability conservation exponentially: $\mathbb{E}_P[\exp(\theta W_T)] = \exp(+\frac{1}{2}\theta^2 T)$, blowing up total mass by `20.09x` at $(\theta = 2, T = 1.5)$ and `90.02x` at $(\theta = 3, T = 1)$.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`GirsanovCameronMartinMathlib.lean`):** 9 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`GirsanovCameronMartinStandalone.lean`):** 11 machine-checked theorems (including verified SOS Gram certificates).
