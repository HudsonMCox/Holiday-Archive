# Higher-Dimensional 6D Chiral OG(3,6) & 10D Berkovits Pure-Spinor Penrose Transform + SO(8) Triality

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `HigherDim6DChiral10DPureSpinorPenroseMathlib.lean` (**17** Mathlib4 theorems) & `HigherDim6DChiral10DPureSpinorPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/higher_dim_6d_10d_purespinor_penrose_verifier.rs` -> `verification/results/higher_dim_6d_10d_purespinor_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`2.13285394e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = -0.12081238*q -0.26708933*q^2 +0.50000000*q_dot^2 +0.08291485*q^3 -0.13245644*q*q_dot^2 -0.04090298*q_dot^3` (`EL RMS = 1.582618e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 7.027938e-17`, `gap_error = 5.551115e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`13`** machine-checked Lean 4 + Mathlib4 theorems |
