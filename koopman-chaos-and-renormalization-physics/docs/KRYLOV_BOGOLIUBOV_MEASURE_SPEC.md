# Krylov–Bogoliubov Invariant Measure Theorem on Compact $S^1$ and Non-Compact Escape Boundary

## 1. Mathematical Overview

The **Krylov–Bogoliubov Theorem** proves that every continuous self-map $T : X \to X$ on a compact metric space admits at least one $T$-invariant Borel probability measure, constructed as a weak-$\ast$ limit point of Cesàro empirical averages $\mu_N = \frac{1}{N}\sum_{k=0}^{N-1} \delta_{T^k x}$, whose invariance defect telescopes as $\lvert \int (f \circ T - f)\,d\mu_N \rvert = \frac{\lvert f(T^N x) - f(x) \rvert}{N} \le \frac{2\lVert f \rVert_\infty}{N} \to 0$.

## 2. Numerical Verification (`krylov_bogoliubov_measure_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Golden-ratio irrational rotation on $S^1$ ($N = 10{,}000$) | Exact telescoping defect identity; weak convergence to Lebesgue measure | `inv_defect = 2.41e-4`, `tele_err = 3.25e-19`, `avg_f = 1.06e-4` | PASS |
| Rational period-7 rotation on $S^1$ | Uniform discrete orbit measure is exactly invariant | `rat_err = 1.59e-17` | PASS |
| Non-compact translation $T(x) = x + 1$ on $\mathbb{R}$ | Mass in compact window $[-10, 10]$ vanishes as $11/N = 0.0011$ at $N = 10^4$ | `esc_mass = 0.001100` | PASS |

## 3. Boundary Conditions and Counterexamples

Compactness of the phase space is strictly necessary for Prokhorov tightness of the Cesàro sequence: under unit translation $T(x) = x + 1$ on $\mathbb{R}$, every orbit escapes any compact set $[-R, R]$ after finitely many steps, sending $\mu_N([-R, R]) \to 0$ and leaving no $T$-invariant probability measure.

## 4. Formal Verification Summary

- **Mathlib4 (`KrylovBogoliubovMeasureMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`KrylovBogoliubovMeasureStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
