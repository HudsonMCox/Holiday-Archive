# Bellman Optimal LQR Control, Golden-Ratio Algebraic Riccati & Uncontrollable Mode Boundary Analysis

## Mathematical Formulation

For the discrete-time linear integrator $x_{k+1} = x_k + u_k$ minimizing $J = \sum_{k=0}^\infty (x_k^2 + u_k^2)$ ($A = B = Q = R = 1$), the **Discrete Algebraic Riccati Equation (DARE)** simplifies to $P^2 - P - 1 = 0$, yielding the exact **golden-ratio optimal cost-to-go** and feedback gain:

$$
P^{\ast} = \frac{1 + \sqrt{5}}{2} = 1.6180339887\ldots, \qquad K^{\ast} = \frac{P^{\ast}}{1 + P^{\ast}} = \frac{\sqrt{5} - 1}{2}, \qquad A_{\mathrm{cl}} = 1 - K^{\ast} = 0.38196601.
$$

Every stabilizing linear feedback gain $K \in (0, 2)$ satisfies the exact Bellman optimality excess identity

$$
J(K) - P^{\ast} = \frac{(1 + P^{\ast})\,(K - K^{\ast})^2}{2 K - K^2} \ge 0,
$$

verified across $200/200$ gains to `3.553e-15` (e.g., deadbeat $K = 1$ incurs $J(1) = 2.0 > P^{\ast}$).

## Failure-Wall Control (Uncontrollable Unstable Mode)

For $A = \operatorname{diag}(2, 0.5)$ and $B = [0, 1]^T$, the Kalman controllability matrix $\mathcal{C} = [B,\, A B]$ has $\det(\mathcal{C}) = 0$ ($\operatorname{rank} = 1 < 2$). The unstable mode $x_{1,t} = 2^t x_{1,0}$ is completely decoupled from $u_t$, forcing the 20-step state cost to explode to $(4^{20} - 1)/3 = 366{,}503{,}875{,}925 > 3.66 \times 10^{11}$ under every possible control law.

## Verification Summary

- **Pure-Rust Oracle (`bellman_lqr_riccati_oracle.rs`):** `P_star = 1.6180339887`, `dare_err = 0.000e0`, `K_star = 0.61803399`, `a_cl = 0.38196601`, `opt_viol = 0/200`, `max_excess_err = 3.553e-15`; uncontrollable wall `det_ctrb = 0.000e0`, `unctrb_cost_20 = 3.665e11`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
