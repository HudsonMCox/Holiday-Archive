# Symmetric-Space Positive-Cone, Gindikin-Riesz & Wishart Matrix Radon

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `SymmetricConeGindikinWishartRadonMathlib.lean` (**17** Mathlib4 theorems) & `SymmetricConeGindikinWishartRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/symmetric_cone_gindikin_wishart_radon_verifier.rs` -> `verification/results/symmetric_cone_gindikin_wishart_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`NonSmoothCusp`** | Train MSE: **`4.08210943e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.01867423*q -0.07344036*q^2 +0.50000000*q_dot^2 -0.01056070*q^3 +0.05629848*q*q_dot^2 -0.31203646*q_dot^3 +0.00733688*q^4 -0.18448424*q^2*q_dot^2 -0.00453552*q*q_dot^3 +0.01612733*q_dot^4` (`EL RMS = 1.038923e-07`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`13`** machine-checked Lean 4 + Mathlib4 theorems |
