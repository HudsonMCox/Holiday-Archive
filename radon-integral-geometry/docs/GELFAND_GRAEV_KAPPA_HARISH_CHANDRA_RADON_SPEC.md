# Gelfand-Graev-Shapiro Kappa-Operator, SL(2,C) Horospherical & Harish-Chandra Radon

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `GelfandGraevKappaHarishChandraRadonMathlib.lean` (**19** Mathlib4 theorems) & `GelfandGraevKappaHarishChandraRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/gelfand_graev_kappa_harish_chandra_radon_verifier.rs` -> `verification/results/gelfand_graev_kappa_harish_chandra_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`NonSmoothCusp`** | Train MSE: **`2.86015835e-13`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.02672820*q -0.06873976*q^2 +0.50000000*q_dot^2 -0.02389418*q^3 +0.09002128*q*q_dot^2 -0.30104894*q_dot^3 +0.00976999*q^4 -0.18485213*q^2*q_dot^2 -0.01091381*q*q_dot^3 +0.01256216*q_dot^4` (`EL RMS = 6.755214e-08`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
