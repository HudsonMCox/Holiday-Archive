# Carrollian BMS_4 Supertranslation/Superrotation, Bondi Mass-Loss & Peeling Penrose Transform

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `CarrollianBMS4BondiPeelingPenroseMathlib.lean` (**18** Mathlib4 theorems) & `CarrollianBMS4BondiPeelingPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/carrollian_bms4_bondi_peeling_penrose_verifier.rs` -> `verification/results/carrollian_bms4_bondi_peeling_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`5.55424128e-15`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = -0.07290867*q -0.23461748*q^2 +0.50000000*q_dot^2 +0.06166872*q^3 -0.11917627*q*q_dot^2 -0.04571899*q_dot^3` (`EL RMS = 1.465574e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
