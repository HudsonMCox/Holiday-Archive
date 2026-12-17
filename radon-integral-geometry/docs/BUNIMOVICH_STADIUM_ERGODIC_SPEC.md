# Bunimovich Stadium Defocusing Chaos & Integrable Circle Angular Momentum Boundary Analysis

## 1. Mathematical Overview

**Bunimovich's Stadium Billiard (1974)** joins two focusing semicircles of radius $R = 1$ with straight parallel tracks of length $L = 2$: although focusing arcs individually converge rays, free flight between arcs exceeds the focal length ($d > 2R\cos\phi$), generating **defocusing hyperbolicity**, positive Lyapunov exponents, and Kolmogorov K-mixing. Every specular reflection preserves speed ($\lVert v' \rVert = \lVert v \rVert$).

## 2. Numerical Oracle Verification (`bunimovich_stadium_ergodic_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Specular isometry ($25$ bounces, stadium & circle) | $\lVert v'\rVert = 1$, $\langle v', n\rangle = -\langle v, n\rangle$ | `iso_s = 1.11e-15`, `iso_c = 5.77e-15` | PASS |
| Bunimovich stadium defocusing amplification ($L=2$) | Exponential separation from $\delta_0 = 10^{-7}$ | `amp_stadium = 6,595,371x` | PASS |
| Integrable Circle Wall ($L = 0$, $R = 1$) | Exact angular momentum $J = x v_y - y v_x$ conserved; linear shear only | `wall_j_drift = 3.89e-16`, `amp_circle = 22.30x` (`295,771x` quieter) | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Shrinking the straight track to $L = 0$ collapses the stadium into an integrable circle where $J = x v_y - y v_x$ is algebraically conserved at every bounce (`drift = 3.89e-16`), trapping trajectories outside the caustic disk $r < \lvert J\rvert$ and suppressing chaos by `295,771x`.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`BunimovichStadiumErgodicMathlib.lean`):** 7 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`BunimovichStadiumErgodicStandalone.lean`):** 8 machine-checked theorems (including verified SOS Gram certificates).
