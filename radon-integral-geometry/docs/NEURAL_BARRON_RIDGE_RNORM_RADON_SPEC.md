# Neural-Barron Space, Ridge-Function & Radon-Total-Variation (R-Norm) Operator Theory

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `NeuralBarronRidgeRNormRadonMathlib.lean` (**16** Mathlib4 theorems) & `NeuralBarronRidgeRNormRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/neural_barron_ridge_rnorm_radon_verifier.rs` -> `verification/results/neural_barron_ridge_rnorm_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`NonSmoothCusp`** | Train MSE: **`1.58285349e-15`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.02910123*q -0.07379602*q^2 +0.50000000*q_dot^2 -0.03482011*q^3 +0.10628590*q*q_dot^2 -0.30547844*q_dot^3 +0.01350539*q^4 -0.21065006*q^2*q_dot^2 -0.01524221*q*q_dot^3 +0.01336394*q_dot^4` (`EL RMS = 7.452909e-08`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`12`** machine-checked Lean 4 + Mathlib4 theorems |
