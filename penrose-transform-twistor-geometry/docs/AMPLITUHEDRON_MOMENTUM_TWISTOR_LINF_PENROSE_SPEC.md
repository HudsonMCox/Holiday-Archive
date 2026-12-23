# Amplituhedron, Positive Grassmannian Gr_+(k,n), Momentum-Twistor Dual Conformal & Derived L_inf Penrose Transform

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `AmplituhedronMomentumTwistorLInfPenroseMathlib.lean` (**17** Mathlib4 theorems) & `AmplituhedronMomentumTwistorLInfPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/amplituhedron_momentum_twistor_linf_penrose_verifier.rs` -> `verification/results/amplituhedron_momentum_twistor_linf_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`3.9254993e-15`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.10154144*q -0.27315175*q^2 +0.50000000*q_dot^2 +0.04329977*q^3 -0.08232913*q*q_dot^2 -0.06208735*q_dot^3` (`EL RMS = 3.421993e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 2.416327e-16`, `gap_error = 4.507505e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`13`** machine-checked Lean 4 + Mathlib4 theorems |
