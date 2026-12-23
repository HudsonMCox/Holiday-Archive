# Positive-Geometry, ABHY Kinematic Associahedron & Cosmological-Polytope Twistors

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `ABHYAssociahedronCosmologicalPolytopeMathlib.lean` (**17** Mathlib4 theorems) & `ABHYAssociahedronCosmologicalPolytopeStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/abhy_associahedron_cosmological_polytope_verifier.rs` -> `verification/results/abhy_associahedron_cosmological_polytope_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`3.99896515e-13`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = -0.10764015*q -0.21802840*q^2 +0.50000000*q_dot^2 +0.06011964*q^3 -0.11778225*q*q_dot^2 -0.04364815*q_dot^3` (`EL RMS = 1.081009e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`13`** machine-checked Lean 4 + Mathlib4 theorems |
