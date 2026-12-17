# Grönwall-Bellman Differential Inequality, Lipschitz Uniqueness & Non-Lipschitz Peano Wall

## Overview

This suite formally verifies the Grönwall-Bellman exponential envelope bound ($u'(t) \le 2 u(t) \implies u(t) \le e^{2t}$) on the nonlinear Bernoulli logistic ODE $u' = 2u - u^2$ (`0/2,001` violations, RK4 error $1.665 \times 10^{-14}$, margin $> 52.63$ at $t = 2$), contrasted with the **non-Lipschitz Peano non-uniqueness wall** on $y' = 2\sqrt{y}, y(0) = 0$ where BOTH $y_1(t) \equiv 0$ and $y_2(t) = t^2$ satisfy the identical IVP to $0.0$ residual while splitting by $+4.0$ at $t = 2$.

## Mathematical Formulation

$$
u'(t) = 2 u(t) - u(t)^2 \le 2 u(t) \implies u(t) = \frac{2}{1 + e^{-2t}} \le e^{2t},
\qquad
\text{vs. non-Lipschitz } y' = 2\sqrt{y},\; y(0) = 0 \implies y_1 \equiv 0,\; y_2(t) = t^2.
$$

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| RK4 logistic max error & Grönwall viols | $1.665 \times 10^{-14}$ / `0` viol | margin $= 52.634$ at $t = 2$ | PASS |
| Wall: Peano $y_1 \equiv 0, y_2 = t^2$ ODE res & split | res $= 0.000 \times 10^0$, split $= 4.0$ | violates Lipschitz uniqueness | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`GronwallBellmanPeanoOdeMathlib.lean`)**: 16 theorems (Bernoulli comparison, complete-square slope bound, Peano derivative & ODE identity, and non-uniqueness disproofs).
- **Standalone Zero-Mathlib (`GronwallBellmanPeanoOdeStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Grönwall exponential envelope, `8x8` Lipschitz Picard contraction, `6x6` Bernoulli damped Lyapunov).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
