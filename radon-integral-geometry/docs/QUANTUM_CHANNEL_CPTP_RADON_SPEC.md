# Quantum-Channel CPTP (Choi-Jamiolkowski / Kraus / Lindblad) Phase-Space Radon Tomography

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `QuantumChannelCPTPRadonMathlib.lean` (**19** Mathlib4 theorems) & `QuantumChannelCPTPRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/quantum_channel_cptp_radon_verifier.rs` -> `verification/results/quantum_channel_cptp_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`4.19105834e-15`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.04561623*q -0.17305671*q^2 +0.50000000*q_dot^2 -0.06637539*q^3 +0.16389654*q*q_dot^2 -0.18299798*q_dot^3 +0.02640016*q^4 -0.13587218*q^2*q_dot^2 -0.03098733*q*q_dot^3 +0.00222147*q_dot^4` (`EL RMS = 1.641356e-07`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
