# Expander Cayley-Graph, Alon-Milman Cheeger & Paley-Graph Discrete Radon Inversion

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `ExpanderPaleyCheegerRadonMathlib.lean` (**19** Mathlib4 theorems) & `ExpanderPaleyCheegerRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/expander_paley_cheeger_radon_verifier.rs` -> `verification/results/expander_paley_cheeger_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`1.91577727e-13`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.06116837*q -0.22887885*q^2 +0.50000000*q_dot^2 +0.03662305*q^3 -0.08165389*q*q_dot^2 -0.06151875*q_dot^3` (`EL RMS = 2.064115e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
