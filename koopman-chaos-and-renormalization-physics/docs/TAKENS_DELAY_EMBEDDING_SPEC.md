# Takens Delay-Coordinate Embedding & Resonant Delay Failure Wall

## 1. Mathematical Overview

**Takens' Embedding Theorem (1981)** guarantees that for a compact smooth $d_A$-dimensional invariant manifold $M$, a generic scalar observable $h : M \to \mathbb{R}$, and a generic time delay $\tau > 0$, the delay-coordinate map

$$
\Phi_{\tau, m}(x) = \bigl(h(x), h(\varphi_\tau(x)), \dots, h(\varphi_{(m-1)\tau}(x))\bigr) \in \mathbb{R}^m
$$

is a smooth embedding (injective immersion) whenever $m > 2 d_A$ ($m = 3$ for a limit cycle $S^1$, $m = 5$ for a 2-torus $T^2$).

## 2. Numerical Oracle Verification (`takens_delay_embedding_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $S^1$ bi-Lipschitz embedding ($m = 3, \tau = 1.1$) | $\inf \lVert \Phi(\theta_1)-\Phi(\theta_2)\rVert / \lVert e^{i\theta_1}-e^{i\theta_2}\rVert > 0$ | `min_bilip = 0.840453`, `min_spd2 = 0.706445` | PASS |
| False-Nearest-Neighbor (FNN) collapse | High FNN at $m = 1 \to 0\%$ at $m = 3$ | `fnn_m1 = 88.61%`, `fnn_m3 = 0.00%` | PASS |
| Quasi-periodic $T^2$ immersion ($m = 5, \omega_2 = \sqrt{2}$) | $\inf \det(J^\top J) > 0$ across $T^2$ | `t2_min_gram = 1.644276` | PASS |
| Resonant Delay Wall ($\tau = T/2 = \pi$) | Self-folding $\Phi_\pi(\theta) = \Phi_\pi(-\theta)$ & rank drop | `wall_dist = 9.164e-16` vs `true_dist = 2.0000`, `wall_spd = 7.499e-32` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Choosing a resonant sampling lag $\tau = T/2 = \pi$ on a pure harmonic observable $h(\theta) = \cos\theta$ collapses $\Phi_\pi(\theta) = (\cos\theta, -\cos\theta, \cos\theta)$ onto a 1D line segment: distinct antipodal states $\theta = \pi/2$ and $3\pi/2$ (chord distance `2.0000`) map to distance `9.164e-16`, and the immersion velocity vanishes simultaneously at $\theta = 0$ (`wall_spd = 7.499e-32`).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayTakensDelayEmbeddingMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayTakensDelayEmbeddingVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
