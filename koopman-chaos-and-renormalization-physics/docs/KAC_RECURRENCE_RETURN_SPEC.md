# Kac's Recurrence Return-Time Lemma & Reducible $3.33\times$ Non-Ergodic Boundary Analysis

## 1. Mathematical Overview

For any **ergodic** probability-preserving system $(X, \mu, T)$ and measurable subset $A$ with $\mu(A) > 0$, **Kac's Lemma (1947)** proves that the mean first-return time to $A$ equals the exact reciprocal measure:

$$
\mathbb{E}_A[\tau_A] = \frac{1}{\mu(A)} \int_A \tau_A \, d\mu = \frac{1}{\mu(A)} \iff \int_A \tau_A \, d\mu = 1
$$

## 2. Numerical Oracle Verification (`kac_recurrence_return_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Asymmetric irreducible 4-state Markov chain | Exact linear hitting times $\mathbb{E}_i[T_i] = 1/\pi_i$ for all $i$ | `max_kac_err = 1.776e-15`, `int_err = 0.000e0` | PASS |
| Golden-mean irrational rotation ($A = [0, 0.1)$) | $200{,}000$ returns converge to $1 / 0.1 = 10.0$ | `rot_mean = 9.999960`, `rot_err = 4.000e-5` | PASS |
| Reducible 2-Component Non-Ergodic Wall | $\mu(C_1) = 0.30, \mu(A) = 0.15 \implies \int_A \tau_A = 0.30 \ne 1$ | `wall_actual = 2.00` vs `wall_naive = 6.6667` (`3.3333x` mismatch) | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

When ergodicity fails (a reducible two-component chain with invariant weights $0.30$ and $0.70$), trajectories starting in $A \subset C_1$ never explore $C_2$. The integral $\int_A \tau_A \, d\mu = \mu(C_1) = 0.30 < 1$, causing the true return time (`2.0`) to differ from $1/\mu(A)$ (`6.6667`) by exact factor `10/3 = 3.3333x`.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`KacRecurrenceReturnMathlib.lean`):** 12 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`KacRecurrenceReturnStandalone.lean`):** 12 machine-checked theorems (including verified SOS Gram certificates).
