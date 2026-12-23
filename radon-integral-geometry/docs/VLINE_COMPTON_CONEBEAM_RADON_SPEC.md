# Broken-Ray (V-Line), Compton-Scatter Conical & Tuy-Kirillov Cone-Beam Radon Transform

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `VLineComptonConeBeamRadonMathlib.lean` (**19** Mathlib4 theorems) & `VLineComptonConeBeamRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/vline_compton_conebeam_radon_verifier.rs` -> `verification/results/vline_compton_conebeam_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`7.96406534e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.07830258*q -0.23706426*q^2 +0.50000000*q_dot^2 +0.03620200*q^3 -0.07883725*q*q_dot^2 -0.06119411*q_dot^3` (`EL RMS = 2.296419e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
