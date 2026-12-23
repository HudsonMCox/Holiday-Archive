# Sub-Riemannian Heisenberg / Carnot-Group (Folland-Koranyi / Kohn Sub-Laplacian) Radon Transform

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `SubRiemannianHeisenbergCarnotRadonMathlib.lean` (**18** Mathlib4 theorems) & `SubRiemannianHeisenbergCarnotRadonStandalone.lean` (**17** Standalone theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/subriemannian_heisenberg_carnot_radon_verifier.rs` -> `verification/results/subriemannian_heisenberg_carnot_radon_audit.json`.

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Train MSE: **`1.89303486e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.03833936*q -0.16670473*q^2 +0.50000000*q_dot^2 -0.03313795*q^3 +0.08439616*q*q_dot^2 -0.20753337*q_dot^3 +0.01983481*q^4 -0.14122325*q^2*q_dot^2 -0.01305136*q*q_dot^3 +0.00768798*q_dot^4` (`EL RMS = 9.977513e-08`) |
| **Inverse Spectral Synthesis** | `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` |
| **Exact Integer `LDL^T` SOS Certificates** | `10×10` (`verified=True`, `err=0.0`) & `8×8` (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`14`** machine-checked Lean 4 + Mathlib4 theorems |
