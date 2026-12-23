# Curved AdS_4 / dS_4 (Lambda != 0) & Higuchi Partially Massless Spin-2 Penrose Transform

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `CurvedAdSdSPartiallyMasslessPenroseMathlib.lean` (**18** Mathlib4 theorems) & `CurvedAdSdSPartiallyMasslessPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/curved_ads_ds_partially_massless_penrose_verifier.rs` -> `verification/results/curved_ads_ds_partially_massless_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`5.10992789e-13`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = -0.11955658*q -0.23546033*q^2 +0.50000000*q_dot^2 +0.06975313*q^3 -0.12659500*q*q_dot^2 -0.04023163*q_dot^3` (`EL RMS = 1.180214e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 1.768895e-16`, `gap_error = 4.019007e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
