# Relativistic Lightcone, Vlasov-Poisson Penrose-Stability & Boltzmann Kinetic Radon

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `LightconeVlasovBoltzmannRadonMathlib.lean` (**19** Mathlib4 theorems) & `LightconeVlasovBoltzmannRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/lightcone_vlasov_boltzmann_radon_verifier.rs` -> `verification/results/lightcone_vlasov_boltzmann_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`2.44912409e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.06318258*q -0.20648329*q^2 +0.50000000*q_dot^2 +0.02941217*q^3 -0.07269068*q*q_dot^2 -0.06224542*q_dot^3` (`EL RMS = 1.597156e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
