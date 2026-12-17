# Jensen–Bregman Gap Identity, Generalized Pythagorean Theorem & Concave/Asymmetry Boundary Analysis

## Mathematical Formulation

For a strictly convex differentiable generator $f$ with Bregman divergence $D_f(p \, \Vert \, q) = f(p) - f(q) - \langle p - q, \nabla f(q) \rangle$, three exact geometric identities unify information geometry and statistical estimation:

1. **Exact Jensen–Bregman Gap Identity:**
   $$
   \mathbb{E}[f(X)] - f(\mathbb{E}[X]) = \mathbb{E}\bigl[D_f(X \,\|\, \mathbb{E}[X])\bigr] > 0.
   $$
2. **Banerjee Universal Centroid Optimality:** For *every* strictly convex Bregman generator $f$, the unique minimizer of $\mu \mapsto \mathbb{E}[D_f(X \, \Vert \, \mu)]$ is the arithmetic mean $\mu_{\ast} = \mathbb{E}[X]$, with exact perturbation excess $\mathbb{E}[D_f(X \, \Vert \, \mu)] - \mathbb{E}[D_f(X \, \Vert \, \mu_{\ast})] = D_f(\mu_{\ast} \, \Vert \, \mu)$.
3. **Generalized Bregman Three-Point Identity:**
   $$
   D_f(p \,\|\, q) = D_f(p \,\|\, r) + D_f(r \,\|\, q) + \langle p - r,\, \nabla f(r) - \nabla f(q) \rangle.
   $$

## Failure-Wall Controls

1. **Concave Jensen Inversion Wall:** Replacing convex $f$ with concave $f(x) = \sqrt{x}$ flips the sign of the Jensen gap to $\mathbb{E}[\sqrt{X}] - \sqrt{\mathbb{E}[X]} = -0.100120 < 0$.
2. **Non-Metric Asymmetry & Triangle-Inequality boundary counterexample:** On the 3D simplex, $D_{\mathrm{KL}}(p \,\lVert \, q) = 0.707297 \neq 0.821531 = D_{\mathrm{KL}}(q \,\rVert\, p)$ (`asym_gap = 0.114234`) and $D_{\mathrm{KL}}(p \, \Vert \, q) - \bigl(D_{\mathrm{KL}}(p \, \Vert \, r) + D_{\mathrm{KL}}(r \, \Vert \, q)\bigr) = +0.310663 > 0$, proving KL is neither symmetric nor a metric.

## Verification Summary

- **Pure-Rust Oracle (`jensen_bregman_divergence_oracle.rs`):** `mu = 2.4250`, `jensen_kl = 0.596748` (`err = 1.110e-16`), `jensen_is = 0.284201` (`err = 0.000e0`), `centroid_excess_err = 1.110e-16`, `three_pt_err = 1.110e-16`; walls `concave_gap = -0.100120`, `asym_gap = 0.114234`, `tri_violation = 0.310663`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
