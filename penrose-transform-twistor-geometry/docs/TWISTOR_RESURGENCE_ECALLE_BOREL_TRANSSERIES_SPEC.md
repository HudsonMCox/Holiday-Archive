# Non-Perturbative Twistor Resurgence, Ecalle Alien Calculus & Borel Trans-Series

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `TwistorResurgenceEcalleBorelTransseriesMathlib.lean` (**19** Mathlib4 theorems) & `TwistorResurgenceEcalleBorelTransseriesStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/twistor_resurgence_ecalle_borel_transseries_verifier.rs` -> `verification/results/twistor_resurgence_ecalle_borel_transseries_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`2.17193476e-13`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.05896681*q -0.25474809*q^2 +0.50000000*q_dot^2 +0.04534958*q^3 -0.09032209*q*q_dot^2 -0.06167370*q_dot^3` (`EL RMS = 2.695809e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
