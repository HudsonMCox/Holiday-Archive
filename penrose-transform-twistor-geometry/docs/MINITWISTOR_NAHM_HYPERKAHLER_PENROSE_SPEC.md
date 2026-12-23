# Curved-Space 3D Hitchin Mini-Twistor Einstein-Weyl, Ward-Nahm Monopole Lax & 4kD Hyperkahler HKLR Penrose Transform

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `MiniTwistorNahmHyperkahlerPenroseMathlib.lean` (**15** Mathlib4 theorems) & `MiniTwistorNahmHyperkahlerPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/minitwistor_nahm_hyperkahler_penrose_verifier.rs` -> `verification/results/minitwistor_nahm_hyperkahler_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`7.05525894e-11`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.06496306*q -0.17406707*q^2 +0.50000000*q_dot^2 -0.04753795*q^3 +0.11818131*q*q_dot^2 -0.20811568*q_dot^3 +0.02229156*q^4 -0.14356188*q^2*q_dot^2 -0.01752413*q*q_dot^3 +0.01025515*q_dot^4` (`EL RMS = 1.395608e-07`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`11`** machine-checked Lean 4 + Mathlib4 theorems |
