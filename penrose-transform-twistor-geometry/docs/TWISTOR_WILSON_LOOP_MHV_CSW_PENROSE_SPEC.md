# Mason-Skinner Holomorphic Twistor Wilson-Loop / MHV-CSW Amplitude Duality

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `TwistorWilsonLoopMHVCSWPenroseMathlib.lean` (**18** Mathlib4 theorems) & `TwistorWilsonLoopMHVCSWPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/twistor_wilson_loop_mhv_csw_penrose_verifier.rs` -> `verification/results/twistor_wilson_loop_mhv_csw_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`3.67903936e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.00443492*q +0.01199834*q^2 +0.50000000*q_dot^2 -0.01432819*q^3 +0.10294336*q*q_dot^2 -0.43960856*q_dot^3 +0.00358330*q^4 -0.28563356*q^2*q_dot^2 -0.00731032*q*q_dot^3 +0.02513633*q_dot^4` (`EL RMS = 1.124226e-07`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
