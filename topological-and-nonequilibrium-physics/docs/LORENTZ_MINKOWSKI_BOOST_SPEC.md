# Special Relativity Lorentz Boost $\mathrm{SO}^{+}(1, 1)$, Rapidity Additivity & Galilean Superluminal Boundary Analysis

## Mathematical Formulation

A $(1+1)$-dimensional orthochronous Lorentz boost $\Lambda(v) \in \mathrm{SO}^{+}(1, 1)$ ($c = 1$, $\lvert v \rvert < 1$, $\gamma = (1 - v^2)^{-1/2}$) acts by $(t', x') = \gamma(t - v x,\, x - v t)$, preserving $\det \Lambda(v) = 1$ and the Minkowski spacetime interval identically:

$$
(t')^2 - (x')^2 = t^2 - x^2.
$$

Under rapidity parameterization $\eta = \operatorname{atanh}(v)$, Lorentz boosts form an abelian one-parameter hyperbolic group $\Lambda(\eta_2)\Lambda(\eta_1) = \Lambda(\eta_1 + \eta_2)$, yielding Einstein velocity composition

$$
v_1 \oplus v_2 = \frac{v_1 + v_2}{1 + v_1 v_2} < 1 \qquad (\forall\, v_1, v_2 \in (-1, 1)).
$$

For $v_1 = v_2 = 0.8$, $v_{\mathrm{rel}} = 40/41 = 0.97560976 < 1$, and at $v = 0.6$ ($\gamma = 5/4, p = 3/4$) the relativistic mass-shell $E^2 - p^2 = 1$ holds to `0.000e0`.

## Failure-Wall Control (Galilean Superluminal & Light-Cone Destruction Wall)

Linear Galilean kinematics fails both causality and null-cone geometry:

- Composing $v_1 = v_2 = 0.8c$ yields $v_{\mathrm{gal}} = 1.6c > c$ (exceeding the speed of light by $+60\%$).
- Boosting a null light ray $(t, x) = (1, 1)$ by $v = 0.8$ produces $(t', x') = (1, 0.2)$ with Minkowski interval $(t')^2 - (x')^2 = 0.96 \neq 0$, destroying the speed-of-light invariance.

## Verification Summary

- **Pure-Rust Oracle (`lorentz_minkowski_boost_oracle.rs`):** `max_det_err = 8.882e-16`, `max_interval_err = 1.013e-13`, `v_rel = 0.97560976`, `rapidity_err = 0.000e0`, `group_err = 1.507e-14`, `mass_sq_err = 0.000e0`; Galilean wall `v_gal = 1.6000`, `excess = 0.6000`, `gal_lightcone_err = 0.9600`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
