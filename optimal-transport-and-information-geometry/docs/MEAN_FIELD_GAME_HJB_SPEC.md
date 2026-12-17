# Mean-Field Games (MFG), Lasry–Lions Monotonicity & Anti-Monotone Bifurcation Walls

- **Mathlib4 Suite:** `HolidayMeanFieldGameHjbMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayMeanFieldGameHjbVerified.lean`
- **Pure-Rust Numerical Oracle:** `mean_field_game_hjb_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `9` proved + `1` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

In a coupled Mean-Field Game (MFG), individual agents minimize private running + entropic cost against the population distribution $m$, while the population evolves under the induced optimal Gibbs policy. Under **Lasry–Lions monotonicity** ($\gamma > 0$), the coupled equilibrium map $F(p) = p - \sigma(-(\Delta b + \gamma(2p-1))/T)$ satisfies

$$
F'(p) = 1 + \frac{2\gamma}{T} p(1 - p) \ge 1 > 0,
$$

certifying a globally unique Nash equilibrium. When crowd-seeking anti-monotonicity crosses $\gamma < -2T$, $F'(1/2) < 0$ triggers a pitchfork symmetry-breaking bifurcation into multiple equilibria.

## 2. Verified Formal & Numerical Results

- **Lasry–Lions Monotone Uniqueness ($\gamma = +2.5$, $T = 0.5$):** Opposite initializations $p_0 = 0.02$ and $p_0 = 0.98$ converge to identical `p* = 0.613707600171` (`uniq_diff = 0.000e0`, `fp_res = 4.441e-16`).
- **Congestion Externality & Price of Anarchy:** Nash equilibrium `J = 1.490151` strictly exceeds social planner optimum `J_soc = 1.476773` (`+0.013378` externality gap).
- **Honest Anti-Monotone Wall ($\gamma = -2.5 < -2T$):** Splits cleanly into two distinct fixed points `p_A = 0.007188` and `p_B = 0.992812` (`gap = 0.985624`).
