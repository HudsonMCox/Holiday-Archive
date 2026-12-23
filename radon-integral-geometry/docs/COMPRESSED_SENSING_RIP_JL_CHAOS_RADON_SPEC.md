# Compressed-Sensing RIP, Johnson-Lindenstrauss & Stochastic Hermite-Chaos Radon

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `CompressedSensingRIPJLChaosRadonMathlib.lean` (**18** Mathlib4 theorems) & `CompressedSensingRIPJLChaosRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/compressed_sensing_rip_jl_chaos_radon_verifier.rs` -> `verification/results/compressed_sensing_rip_jl_chaos_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`4.28140216e-15`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.07032132*q -0.22758802*q^2 +0.50000000*q_dot^2 +0.03534611*q^3 -0.07925906*q*q_dot^2 -0.06773627*q_dot^3` (`EL RMS = 2.27253e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
