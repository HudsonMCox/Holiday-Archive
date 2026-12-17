# Convex QP Karush–Kuhn–Tucker (KKT) Complementary Slackness & Non-Convex Saddle Trap Boundary Analysis

## Mathematical Formulation

For the strictly convex quadratic program

$$
\min_{x, y \ge 0} \; (x - 3)^2 + (y - 2)^2 \qquad \text{subject to} \quad x + y \le 3,
$$

the **Karush–Kuhn–Tucker (KKT)** conditions are both necessary and sufficient for global optimality, uniquely identifying $(x^{\ast}, y^{\ast}) = (2, 1)$ with active multiplier $\lambda_1 = 2 > 0$, inactive multipliers $\lambda_2 = \lambda_3 = 0$, and zero duality gap $f^{\ast} = d(\lambda_1) = 2.0$ (`kkt_res = 0.000e0`, `duality_gap = 0.000e0`, `0` violations across feasible grid points):

$$
(x - 3)^2 + (y - 2)^2 - 2 = (x - 2)^2 + (y - 1)^2 + 2\,(3 - x - y) \ge 0.
$$

## Failure-Wall Control (Non-Convex KKT Global-Maximum Trap)

Dropping convexity via $\min_{-1 \le x \le 1} (-x^2)$ breaks KKT sufficiency: $x_{\mathrm{KKT}} = 0$ with $\mu_1 = \mu_2 = 0$ satisfies every KKT condition (`trap_grad = 0.000e0`), yet $h(0) = 0$ is the **strict global maximum**, suboptimal by $+1.0$ relative to the true minima $h(\pm 1) = -1$.

## Verification Summary

- **Pure-Rust Oracle (`karush_kuhn_tucker_qp_oracle.rs`):** `f_star = 2.000000`, `d_star = 2.000000`, `kkt_res = 0.000e0`, `duality_gap = 0.000e0`, `opt_viol = 0`, `min_excess = 0.212200`; non-convex wall `trap_grad = 0.000e0`, `trap_val = 0.0000`, `true_min = -1.0000`, `trap_subopt = 1.0000`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
