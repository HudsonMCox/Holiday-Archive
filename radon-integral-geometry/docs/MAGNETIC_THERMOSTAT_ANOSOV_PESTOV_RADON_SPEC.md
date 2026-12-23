# Magnetic-Geodesic, Thermostat & Anosov-Flow Pestov Attenuated Tensor Radon

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `MagneticThermostatAnosovPestovRadonMathlib.lean` (**19** Mathlib4 theorems) & `MagneticThermostatAnosovPestovRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/magnetic_thermostat_anosov_pestov_radon_verifier.rs` -> `verification/results/magnetic_thermostat_anosov_pestov_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`9.81688062e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.06190657*q -0.21930033*q^2 +0.50000000*q_dot^2 +0.03339611*q^3 -0.07748567*q*q_dot^2 -0.06251956*q_dot^3` (`EL RMS = 1.871635e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
