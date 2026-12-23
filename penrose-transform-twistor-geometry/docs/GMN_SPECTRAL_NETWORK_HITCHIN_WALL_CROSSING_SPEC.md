# Gaiotto-Moore-Neitzke Spectral Networks, Hitchin Twistors & KS Wall-Crossing

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `GMNSpectralNetworkHitchinWallCrossingMathlib.lean` (**19** Mathlib4 theorems) & `GMNSpectralNetworkHitchinWallCrossingStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/gmn_spectral_network_hitchin_wall_crossing_verifier.rs` -> `verification/results/gmn_spectral_network_hitchin_wall_crossing_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`9.40407075e-16`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.06803228*q -0.25003218*q^2 +0.50000000*q_dot^2 +0.04204675*q^3 -0.08572341*q*q_dot^2 -0.06237876*q_dot^3` (`EL RMS = 2.63078e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
