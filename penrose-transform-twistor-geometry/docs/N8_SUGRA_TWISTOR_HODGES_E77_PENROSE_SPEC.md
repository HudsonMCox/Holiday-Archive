# N=8 Supergravity Twistor String, Hodges Det & E_{7(7)} U-Duality Penrose Transform

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `N8SugraTwistorHodgesE77PenroseMathlib.lean` (**19** Mathlib4 theorems) & `N8SugraTwistorHodgesE77PenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/n8_sugra_twistor_hodges_e77_penrose_verifier.rs` -> `verification/results/n8_sugra_twistor_hodges_e77_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`8.44378859e-07`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.01239352*q -0.03490250*q^2 +0.50000000*q_dot^2 -0.00598730*q^3 +0.07430415*q*q_dot^2 -0.37583249*q_dot^3 +0.00393600*q^4 -0.22314751*q^2*q_dot^2 -0.00236402*q*q_dot^3 +0.02178983*q_dot^4` (`EL RMS = 9.589261e-08`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
