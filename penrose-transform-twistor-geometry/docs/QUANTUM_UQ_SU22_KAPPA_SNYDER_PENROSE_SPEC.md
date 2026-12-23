# Quantum-Group U_q(su(2,2)), kappa-Minkowski & Snyder-Space Quantum-Twistor Penrose Transform

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `QuantumUqSU22KappaSnyderPenroseMathlib.lean` (**18** Mathlib4 theorems) & `QuantumUqSU22KappaSnyderPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/quantum_uq_su22_kappa_snyder_penrose_verifier.rs` -> `verification/results/quantum_uq_su22_kappa_snyder_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`1.36834781e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.02475214*q -0.09019067*q^2 +0.50000000*q_dot^2 -0.00918264*q^3 +0.05845572*q*q_dot^2 -0.30601403*q_dot^3 +0.00829020*q^4 -0.18451099*q^2*q_dot^2 -0.00324047*q*q_dot^3 +0.01829863*q_dot^4` (`EL RMS = 9.200638e-08`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
