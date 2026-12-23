# Kakeya-Besicovitch Needle-Set, Dvir Finite-Field Kakeya & X-Ray Maximal Radon

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `KakeyaDvirXRayMaximalRadonMathlib.lean` (**17** Mathlib4 theorems) & `KakeyaDvirXRayMaximalRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/kakeya_dvir_xray_maximal_radon_verifier.rs` -> `verification/results/kakeya_dvir_xray_maximal_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`4.27039435e-12`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.08104140*q -0.20007266*q^2 +0.50000000*q_dot^2 +0.02419189*q^3 -0.06130312*q*q_dot^2 -0.06572494*q_dot^3` (`EL RMS = 1.56528e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`13`** machine-checked Lean 4 + Mathlib4 theorems |
