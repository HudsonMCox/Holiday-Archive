# Algorithmic Game Theory: Optimistic Mirror Descent (OMD) & Last-Iterate Nash Convergence

- **Mathlib4 Suite:** `HolidayOptimisticMirrorGameMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayOptimisticMirrorGameVerified.lean`
- **Pure-Rust Numerical Oracle:** `optimistic_mirror_game_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `7` proved + `1` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

In two-player bilinear zero-sum saddle-point games $\min_x \max_y x^\top A y$, vanilla simultaneous Gradient Descent–Ascent (GDA) expands the squared distance to Nash Equilibrium strictly at every iteration for **every** positive step size $\eta > 0$:

$$
\lVert z_{t+1}^{\mathrm{GDA}} \rVert^2 = (1 + \eta^2) \lVert z_t \rVert^2 > \lVert z_t \rVert^2.
$$

In contrast, **Extragradient / Optimistic Mirror Descent (OMD)** introduces an exact fourth-order stabilizing Lyapunov contraction factor for all $0 < \eta < 1$:

$$
\lVert z_{t+1}^{\mathrm{EG}} \rVert^2 = (1 - \eta^2 + \eta^4) \lVert z_t \rVert^2 < \lVert z_t \rVert^2, \qquad \min_{\eta} (1 - \eta^2 + \eta^4) = \frac{3}{4}.
$$

## 2. Verified Formal & Numerical Results

- **Bilinear Saddle ($\eta = 0.35$, $T = 80$):** Vanilla GDA explodes to $\lVert z_{80} \rVert = 1.0173 \times 10^2$ while Extragradient contracts monotonically (`0` Lyapunov violations) to `1.0579e-2`, matching analytical $(1 - \eta^2 + \eta^4)^{40}$ to machine precision.
- **Rock–Paper–Scissors Simplex ($\eta = 0.25$, $T = 400$):** Vanilla MWU/Hedge diverges to the simplex boundary (`KL = 6.3618`), whereas Optimistic MWU (OMWU) converges last-iterate to Nash (`KL = 1.253e-4`, `5.1e4x` closer).
- **Honest Step-Size Wall ($\eta = 1.15 > 1$):** Factor $1 - \eta^2 + \eta^4 = 1.4265 > 1$ triggers clean divergence (`||z_40|| = 1.218e3`).
