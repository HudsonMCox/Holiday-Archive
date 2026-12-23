# Derived-Category D^b(Coh(PT)) <-> D-Module Penrose-Radon & Beilinson Exceptional Collection

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `DerivedCategoryDModuleBeilinsonPenroseMathlib.lean` (**19** Mathlib4 theorems) & `DerivedCategoryDModuleBeilinsonPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/derived_category_dmodule_beilinson_penrose_verifier.rs` -> `verification/results/derived_category_dmodule_beilinson_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`9.8916853e-13`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.07731327*q -0.24846560*q^2 +0.50000000*q_dot^2 +0.04009183*q^3 -0.08332642*q*q_dot^2 -0.06083970*q_dot^3` (`EL RMS = 2.584061e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
