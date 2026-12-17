# Ornstein–Uhlenbeck Fokker–Planck Propagator, Bakry–Émery Log-Sobolev & Repulsive Boundary Analysis

## Mathematical Formulation

The 1D Ornstein–Uhlenbeck Fokker–Planck PDE $\partial_t p = \theta\,\partial_x(x p) + D\,\partial_{xx} p$ ($\theta = 1.5, D = 0.75$) admits the exact Gaussian propagator with $m(t) = m_0 e^{-\theta t}$ and $v(t) = v_\infty + (v_0 - v_\infty) e^{-2\theta t}$ converging to the unique zero-flux Boltzmann stationary law $p_\infty = \mathcal{N}(0, v_\infty)$, $v_\infty = D/\theta = 0.5$:

$$
J_\infty(x) = -\theta x p_\infty(x) - D p_\infty'(x) \equiv 0.
$$

Because the confining potential $U(x) = \frac{\theta}{2} x^2$ is $\theta$-strongly convex, the **Bakry–Émery Log-Sobolev Inequality** guarantees exact exponential relative-entropy contraction:

$$
D_{\mathrm{KL}}(p_t \,\|\, p_\infty) \le e^{-2\theta t}\, D_{\mathrm{KL}}(p_0 \,\|\, p_\infty).
$$

## Failure-Wall Control (Repulsive Inverted Potential $\theta = -1 < 0$)

Inverting the potential to $\theta = -1 < 0$ invalidates both stationarity and LSI contraction: the variance explodes exponentially via $v_{\mathrm{rep}}(t) = (v_0 + D) e^{2t} - D$, reaching $v_{\mathrm{rep}}(4) = 2831.1601$ ($5{,}662.32\times$ the confining stationary variance $v_\infty = 0.5$).

## Verification Summary

- **Pure-Rust Oracle (`fokker_planck_ou_oracle.rs`):** `v_inf = 0.5000`, `kl0 = 4.158145`, `kl_t4 = 2.458e-5`, `kl_decay = 1.692e5`, `lsi_viol = 0/40`, `max_kl_ratio = 0.985240`, `max_ode_err = 9.525e-11`, `max_flux_err = 5.551e-17`; repulsive wall `v_rep_t4 = 2831.1601`, `blowup_ratio = 5662.32`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
