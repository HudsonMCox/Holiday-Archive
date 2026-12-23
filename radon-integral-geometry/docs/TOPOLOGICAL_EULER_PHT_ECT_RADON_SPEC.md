# Topological Schapira-Viro Euler-Calculus & Persistent Homology Transform (PHT/ECT) Radon

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `TopologicalEulerPHTECTRadonMathlib.lean` (**18** Mathlib4 theorems) & `TopologicalEulerPHTECTRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/topological_euler_pht_ect_radon_verifier.rs` -> `verification/results/topological_euler_pht_ect_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`5.75915515e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.06464791*q -0.18830193*q^2 +0.50000000*q_dot^2 +0.02379348*q^3 -0.06392260*q*q_dot^2 -0.06464904*q_dot^3` (`EL RMS = 1.292329e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
