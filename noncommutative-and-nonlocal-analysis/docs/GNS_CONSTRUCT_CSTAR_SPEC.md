# GNS $C^\ast$-Algebra Representation, State Positivity & Indefinite Trace-$1$ Boundary Analysis

## 1. Mathematical Overview

The **Gelfand–Naimark–Segal (GNS) Construction (1943/1947)** associates to every positive normalized state $\omega$ on a $C^\ast$-algebra $\mathcal{A}$ a Hilbert space $\mathcal{H}_\omega$, a cyclic unit vector $\Omega$, and a $\ast$-representation $\pi_\omega$ satisfying $\langle \Omega, \pi_\omega(A)\Omega \rangle = \omega(A)$ and the state **Cauchy–Schwarz inequality** $\lvert \omega(A^\ast B) \rvert^2 \le \omega(A^\ast A)\omega(B^\ast B)$.

## 2. Numerical Oracle Verification (`gns_state_positivity_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Faithful density state $\rho = \operatorname{diag}(0.5, 0.3, 0.2)$ ($64$ pairs) | $0$ positivity/CS violations, exact cyclic GNS vector $\Omega = \sqrt{\rho}$ | `pos_viols = 0`, `cs_viols = 0`, `gns_err = 1.11e-16` | PASS |
| Indefinite Trace-$1$ Wall ($\sigma = \operatorname{diag}(1.2, 0.3, -0.5)$) | $\operatorname{Tr}(\sigma) = 1$, yet $\omega_\sigma(E_{33}^\top E_{33}) = -0.5 < 0$ | `wall_tr = 1.0000`, `wall_neg_val = -0.5000` | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Unit normalization ($\operatorname{Tr}(\sigma) = 1$) without positivity breaks the GNS inner product: $\sigma = \operatorname{diag}(1.2, 0.3, -0.5)$ assigns strictly negative norm-squared `-0.5000` to the positive element $E_{33}^\top E_{33}$, obstructing Hilbert-space completion.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`GnsConstructCstarMathlib.lean`):** 11 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`GnsConstructCstarStandalone.lean`):** 11 machine-checked theorems (including verified SOS Gram certificates).
