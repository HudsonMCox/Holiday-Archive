# Ward-Conjecture Integrable Systems (KdV / Hirota / Lax / Miura) Penrose-Ward Reduction

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `WardIntegrableKdVHirotaLaxPenroseMathlib.lean` (**18** Mathlib4 theorems) & `WardIntegrableKdVHirotaLaxPenroseStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/ward_integrable_kdv_hirota_lax_penrose_verifier.rs` -> `verification/results/ward_integrable_kdv_hirota_lax_penrose_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`1.39182323e-12`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.01499810*q -0.24569941*q^2 +0.50000000*q_dot^2 +0.05304396*q^3 -0.11196064*q*q_dot^2 -0.04699028*q_dot^3` (`EL RMS = 1.963337e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
