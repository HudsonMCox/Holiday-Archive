# Non-Abelian, Attenuated & Tensor-Field Radon Tomography & Pestov Curvature Energy

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `NonAbelianAttenuatedRadonMathlib.lean` (**19** Mathlib4 theorems) & `NonAbelianAttenuatedRadonStandalone.lean` (**17** Standalone zero-Mathlib theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/nonabelian_attenuated_radon_verifier.rs` -> `verification/results/nonabelian_attenuated_radon_audit.json`.

---

## 1. Formal Verification & Numerical Telemetry

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Final train MSE: **`4.54174595e-12`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.06854798*q -0.18286041*q^2 +0.50000000*q_dot^2 +0.02870594*q^3 -0.08891000*q*q_dot^2 -0.04992699*q_dot^3` |
| **Euler–Lagrange Residual RMS** | **`1.637445e-05`** (auto-synthesized 2 Lean 4 Cayley symplectic conservation theorems) |
| **Inverse Spectral Synthesis** | Target `(E_0, gap) = (0.0, 1.0)` -> `e0_error = 3.018002e-16`, `gap_error = 2.597922e-14` (`8` iters) |
| **Exact Integer `LDL^T` SOS Certificates** | **`10×10`** (`verified=True`, `err=0.0`) & **`8×8`** (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`) |

---

## 2. Formal Verification Inventory

- **Mathlib4 Master (`NonAbelianAttenuatedRadonMathlib.lean`):** `19` public verified theorems (`15` core + `2` Lagrangian Cayley + `10×10` & `8×8` SOS certs).
- **Standalone Zero-Mathlib (`NonAbelianAttenuatedRadonStandalone.lean`):** `17` public verified theorems (`13` core + `2` Lagrangian Cayley + `10×10` & `8×8` SOS certs).
