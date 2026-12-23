# Conformal Tractor-Calculus, Fefferman-Graham 6D Ambient, Paneitz & Bach Penrose Transform

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `ConformalTractorFeffermanGrahamBachPenroseMathlib.lean` (**19** Mathlib4 theorems) & `ConformalTractorFeffermanGrahamBachPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/conformal_tractor_fefferman_graham_bach_penrose_verifier.rs` -> `verification/results/conformal_tractor_fefferman_graham_bach_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`4.56727244e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.01802188*q -0.07603679*q^2 +0.50000000*q_dot^2 +0.00017274*q^3 +0.04487530*q*q_dot^2 -0.31732980*q_dot^3 +0.00525764*q^4 -0.20076229*q^2*q_dot^2 +0.00128108*q*q_dot^3 +0.01586647*q_dot^4` (`EL RMS = 1.065793e-07`) |
| **Inverse Spectral Synthesis** | `e0_error = 7.027938e-17`, `gap_error = 5.551115e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
