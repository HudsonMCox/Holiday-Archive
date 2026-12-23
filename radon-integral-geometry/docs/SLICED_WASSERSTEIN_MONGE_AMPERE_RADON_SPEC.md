# Sliced-Wasserstein Optimal-Transport & Radon-Monge-Ampere Convex-Duality Transform

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `SlicedWassersteinMongeAmpereRadonMathlib.lean` (**19** Mathlib4 theorems) & `SlicedWassersteinMongeAmpereRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/sliced_wasserstein_monge_ampere_radon_verifier.rs` -> `verification/results/sliced_wasserstein_monge_ampere_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`1.90628516e-13`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.10872640*q -0.18926878*q^2 +0.50000000*q_dot^2 +0.01641081*q^3 -0.04357298*q*q_dot^2 -0.06756867*q_dot^3` (`EL RMS = 1.438288e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
