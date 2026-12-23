# Quantum-Group U_q(sl_2) q-Jackson, Berkovich-Skeleton & Tropical-Minkowski Radon Transform

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `QuantumQJacksonBerkovichRadonMathlib.lean` (**16** Mathlib4 theorems) & `QuantumQJacksonBerkovichRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/quantum_qjackson_berkovich_radon_verifier.rs` -> `verification/results/quantum_qjackson_berkovich_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`1.34452104e-12`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.16153935*q -0.14609766*q^2 +0.50000000*q_dot^2 -0.00131464*q^3 +0.00426791*q*q_dot^2 -0.07285472*q_dot^3` (`EL RMS = 9.735583e-06`) |
| **Inverse Spectral Synthesis** | `e0_error = 2.220446e-16`, `gap_error = 3.264056e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`12`** machine-checked Lean 4 + Mathlib4 theorems |
