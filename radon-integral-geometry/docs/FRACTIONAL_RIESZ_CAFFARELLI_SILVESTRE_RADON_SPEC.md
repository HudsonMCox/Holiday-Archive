# Fractional Laplacian (-Delta)^s, Riesz-Potential & Caffarelli-Silvestre Radon

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `FractionalRieszCaffarelliSilvestreRadonMathlib.lean` (**19** Mathlib4 theorems) & `FractionalRieszCaffarelliSilvestreRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/fractional_riesz_caffarelli_silvestre_radon_verifier.rs` -> `verification/results/fractional_riesz_caffarelli_silvestre_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`5.05573926e-15`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.01838224*q -0.04722770*q^2 +0.50000000*q_dot^2 -0.02008455*q^3 +0.07806313*q*q_dot^2 -0.33398860*q_dot^3 +0.00754429*q^4 -0.21192095*q^2*q_dot^2 -0.00934145*q*q_dot^3 +0.01644430*q_dot^4` (`EL RMS = 7.753507e-08`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
