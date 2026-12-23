# Arithmetic Finite-Field F_q, Kloosterman-Weil & Adelic Tamagawa Radon Transform

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `ArithmeticFqKloostermanAdelicRadonMathlib.lean` (**19** Mathlib4 theorems) & `ArithmeticFqKloostermanAdelicRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/arithmetic_fq_kloosterman_adelic_radon_verifier.rs` -> `verification/results/arithmetic_fq_kloosterman_adelic_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Train MSE: **`0.00178659103`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.10495268*q -0.22377582*q^2 +0.50000000*q_dot^2 +0.02651133*q^3 -0.06023495*q*q_dot^2 -0.06672848*q_dot^3` (`EL RMS = 2.172706e-05`) |
| **Inverse Spectral Synthesis** | `e0_error = 7.027938e-17`, `gap_error = 5.551115e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked Lean 4 + Mathlib4 theorems |
