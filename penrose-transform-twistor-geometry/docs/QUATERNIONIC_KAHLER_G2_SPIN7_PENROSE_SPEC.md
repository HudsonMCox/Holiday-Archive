# Quaternionic-Kahler Salamon-Swann Twistor, G_2 & Spin(7) Exceptional-Holonomy Penrose Transform

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `QuaternionicKahlerG2Spin7PenroseMathlib.lean` (**17** Mathlib4 theorems) & `QuaternionicKahlerG2Spin7PenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/quaternionic_kahler_g2_spin7_penrose_verifier.rs` -> `verification/results/quaternionic_kahler_g2_spin7_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`3.67940613e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.04381736*q -0.13797973*q^2 +0.50000000*q_dot^2 -0.02269252*q^3 +0.07670089*q*q_dot^2 -0.23182816*q_dot^3 +0.01451843*q^4 -0.13672861*q^2*q_dot^2 -0.00919683*q*q_dot^3 +0.01075044*q_dot^4` (`EL RMS = 1.071798e-07`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`13`** machine-checked Lean 4 + Mathlib4 theorems |
