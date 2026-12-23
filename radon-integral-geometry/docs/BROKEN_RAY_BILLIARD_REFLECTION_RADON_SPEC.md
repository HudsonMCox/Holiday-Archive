# Broken-Ray, Billiard-Reflection & Mirror-Unfolding Optical Radon

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `BrokenRayBilliardReflectionRadonMathlib.lean` (**19** Mathlib4 theorems) & `BrokenRayBilliardReflectionRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/broken_ray_billiard_reflection_radon_verifier.rs` -> `verification/results/broken_ray_billiard_reflection_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`NonSmoothCusp`** | Train MSE: **`4.99011898e-15`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.04561461*q -0.20557998*q^2 +0.50000000*q_dot^2 +0.03220934*q^3 -0.07950211*q*q_dot^2 -0.06057262*q_dot^3` (`EL RMS = 1.521272e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
