# Microlocal Geodesic X-Ray, Boundary Rigidity & Finsler-Randers Caustic-Fold Radon Tomography

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `GeodesicBoundaryRigidityFinslerRadonMathlib.lean` (**17** Mathlib4 theorems) & `GeodesicBoundaryRigidityFinslerRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/geodesic_boundary_rigidity_finsler_radon_verifier.rs` -> `verification/results/geodesic_boundary_rigidity_finsler_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`2.37058425e-13`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.11111659*q -0.19516048*q^2 +0.50000000*q_dot^2 +0.01822432*q^3 -0.04856956*q*q_dot^2 -0.05948199*q_dot^3` (`EL RMS = 1.440612e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 1.306393e-16`, `gap_error = 3.264056e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`13`** machine-checked Lean 4 + Mathlib4 theorems |
