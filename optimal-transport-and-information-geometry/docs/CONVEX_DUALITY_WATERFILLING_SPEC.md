# Convex KKT Strong Duality, Shannon Water-Filling & Non-Convex Gap Wall

## 1. Domain & Governing Mathematics

For a convex optimization problem satisfying Slater's strict feasibility condition, strong duality holds ($p^{\ast} = d^{\ast}$) and the Karush-Kuhn-Tucker (KKT) stationarity and complementary-slackness conditions are both necessary and sufficient for global optimality. In Shannon multi-channel power allocation ($\min -\sum_i \ln(\sigma_i^2 + p_i)$ subject to $p_i \ge 0,\; \sum_i p_i \le P_{\mathrm{tot}}$), KKT yields the exact Water-Filling law:

$$
p_i^{\ast} = \max(0, \mu - \sigma_i^2), \qquad \lambda^{\ast} = \frac{1}{\mu}.
$$

When convexity is lost---for example minimizing $(x - 1/2)^2$ over the discrete binary set $x \in \lbrace 0, 1 \rbrace$---weak duality $d^{\ast} \le p^{\ast}$ still holds, but the Lagrangian dual relaxes onto the convex hull $[0, 1]$ ($d^{\ast} = 0$), exposing a strict non-zero duality gap $p^{\ast} - d^{\ast} = 1/4 > 0$.

## 2. Pure-Rust Numerical Oracle & Honest Non-Convex Duality-Gap Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Convex Water-Filling KKT ($P_{\mathrm{tot}} = 3.0$) | Strong duality gap / max KKT res / capacity gain | Gap $4.44 \times 10^{-16}$ / KKT res $8.88 \times 10^{-16}$ / $+0.4090$ nats over uniform |
| $100$ Random Feasible Dual Multipliers | Weak duality $g(\lambda) \le p^{\ast}$ violations | $0 / 100$ ($0\%$) |
| Honest Non-Convex Wall ($x \in \lbrace 0, 1 \rbrace$) | Primal $p^{\ast}$ vs. convex-hull dual $d^{\ast}$ | $p^{\ast} = 0.2500 > d^{\ast} = 0.0000$ (strict gap $= 0.2500 > 0$!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayConvexDualityWaterfillingMaster.lean`):** Machine-checked proofs of exact water level $\mu = 49/30$, budget conservation, weak duality, complementary slackness, binary non-convex gap $1/4$, and refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayConvexDualityWaterfillingVerified.lean`):** Kernel-checked integer KKT & duality theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
