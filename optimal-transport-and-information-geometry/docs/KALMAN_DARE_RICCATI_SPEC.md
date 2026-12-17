# Discrete Algebraic Riccati Equations (DARE), Joseph-Form Stability & Observability Walls

- **Mathlib4 Suite:** `HolidayKalmanDareRiccatiMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayKalmanDareRiccatiVerified.lean`
- **Pure-Rust Numerical Oracle:** `kalman_dare_riccati_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `7` proved + `2` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

The optimal Bayesian state covariance in a linear Gaussian system evolves via the Discrete-Time Algebraic Riccati Operator:

$$
P_{k+1} = \mathcal{R}(P_k) = Q + A P_k A^\top - A P_k C^\top (C P_k C^\top + R)^{-1} C P_k A^\top.
$$

When $(A, C)$ is observable and $(A, Q^{1/2})$ is controllable, $\mathcal{R}$ is Loewner-order monotone and contracts globally to a unique positive-definite fixed point $P^{\ast}$. Under stiff sensor noise $R \ll P$, the naive update $(I - K C) P$ loses symmetry and positive-semidefiniteness in floating-point arithmetic, whereas the **Joseph stabilized form**

$$
P_{+} = (I - K C) P (I - K C)^\top + K R K^\top \succeq 0
$$

is algebraically a sum of congruent positive-semidefinite terms.

## 2. Verified Formal & Numerical Results

- **Global DARE Contraction ($10{,}000\times$ Initial Spread):** $P_0 = 0.01 I$ and $P_0 = 100 I$ converge to identical $P^{\ast}$ (`conv_diff = 1.210e-16`, `dare_res = 2.776e-17`, `0` Loewner monotonicity violations).
- **Stiff Oblique Sensor ($R = 10^{-13}$):** Joseph form stays strictly PSD (`min_eig = +6.706e-14`) while naive `(I - KC)P` collapses into a negative eigenvalue (`min_eig = -3.828e-11`).
- **Honest Unobservable Mode Wall ($C = [0, 1]$, $\det \mathcal{O} = 0$):** Position variance diverges to `P_pos(200) = 13.00` vs observable steady-state `P_pos* = 0.2114`.
