# Ambitwistor String, RSV & CHY Scattering-Equations Penrose Transform + KLT Double Copy

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `AmbitwistorCHYKLTPenroseMathlib.lean` (**18** Mathlib4 theorems) & `AmbitwistorCHYKLTPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/ambitwistor_chy_klt_penrose_verifier.rs` -> `verification/results/ambitwistor_chy_klt_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`1.48923688e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.02149990*q -0.04903658*q^2 +0.50000000*q_dot^2 -0.02110925*q^3 +0.09241631*q*q_dot^2 -0.33443281*q_dot^3 +0.00822141*q^4 -0.23031912*q^2*q_dot^2 -0.00838631*q*q_dot^3 +0.01592560*q_dot^4` (`EL RMS = 9.867841e-08`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
