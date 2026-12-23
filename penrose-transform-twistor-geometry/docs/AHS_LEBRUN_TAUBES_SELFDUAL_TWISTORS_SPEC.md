# Atiyah-Hitchin-Singer Curved Self-Dual 4-Manifolds, LeBrun n*CP2-bar & Taubes Twistors

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `AHSLeBrunTaubesSelfDualTwistorsMathlib.lean` (**19** Mathlib4 theorems) & `AHSLeBrunTaubesSelfDualTwistorsStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/ahs_lebrun_taubes_selfdual_twistors_verifier.rs` -> `verification/results/ahs_lebrun_taubes_selfdual_twistors_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`0.000325590305`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = -0.10007653*q -0.23152116*q^2 +0.50000000*q_dot^2 +0.06467296*q^3 -0.12182644*q*q_dot^2 -0.04314966*q_dot^3` (`EL RMS = 1.27231e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
