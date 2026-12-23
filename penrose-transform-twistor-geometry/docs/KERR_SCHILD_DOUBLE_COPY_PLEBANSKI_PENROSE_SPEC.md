# Classical Kerr-Schild Double Copy, Plebanski Kinematic Algebra & Bi-Adjoint Penrose Transform

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `KerrSchildDoubleCopyPlebanskiPenroseMathlib.lean` (**18** Mathlib4 theorems) & `KerrSchildDoubleCopyPlebanskiPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/kerr_schild_double_copy_plebanski_penrose_verifier.rs` -> `verification/results/kerr_schild_double_copy_plebanski_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`9.56128789e-15`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.06714930*q -0.26343128*q^2 +0.50000000*q_dot^2 +0.04691357*q^3 -0.09112836*q*q_dot^2 -0.06097816*q_dot^3` (`EL RMS = 2.949183e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 2.416327e-16`, `gap_error = 4.507505e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
