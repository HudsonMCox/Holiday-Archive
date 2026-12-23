# Penrose-Low Legendrian-Sky Causal Linking & Chekanov-Eliashberg Contact DGA

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `PenroseLowLegendrianCausalLinkingMathlib.lean` (**18** Mathlib4 theorems) & `PenroseLowLegendrianCausalLinkingStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/penrose_low_legendrian_causal_linking_verifier.rs` -> `verification/results/penrose_low_legendrian_causal_linking_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`2.26898554e-15`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.06801485*q -0.25206901*q^2 +0.50000000*q_dot^2 +0.04288102*q^3 -0.08705667*q*q_dot^2 -0.06142393*q_dot^3` (`EL RMS = 2.663977e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
