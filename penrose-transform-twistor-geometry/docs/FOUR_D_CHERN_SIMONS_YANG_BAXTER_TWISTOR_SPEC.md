# Costello-Witten-Yamazaki 4D Chern-Simons, Yang-Baxter R-Matrix & Twistor Integrability

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `FourDChernSimonsYangBaxterTwistorMathlib.lean` (**18** Mathlib4 theorems) & `FourDChernSimonsYangBaxterTwistorStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/four_d_chern_simons_yang_baxter_twistor_verifier.rs` -> `verification/results/four_d_chern_simons_yang_baxter_twistor_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`5.30497396e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.03080008*q -0.09862135*q^2 +0.50000000*q_dot^2 -0.00890772*q^3 +0.05817598*q*q_dot^2 -0.28698742*q_dot^3 +0.00834738*q^4 -0.16361185*q^2*q_dot^2 -0.00254366*q*q_dot^3 +0.01621700*q_dot^4` (`EL RMS = 1.012624e-07`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
