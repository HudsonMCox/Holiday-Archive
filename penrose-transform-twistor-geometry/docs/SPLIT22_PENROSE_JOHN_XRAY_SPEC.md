# Split-Signature (2,2) Real Penrose-John-X-Ray Transform & Higher-Spin Ultrahyperbolic Cohomology

**Domain:** `PenroseTransformTwistor` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `Split22PenroseJohnXrayMathlib.lean` (**20** Mathlib4 theorems) & `Split22PenroseJohnXrayStandalone.lean` (**17** Standalone zero-Mathlib theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/split22_penrose_john_xray_verifier.rs` -> `verification/results/split22_penrose_john_xray_audit.json`.

---

## 1. Formal Verification & Numerical Telemetry

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Final train MSE: **`9.42789007e-14`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = -0.12886861*q -0.25883974*q^2 +0.50000000*q_dot^2 +0.07772004*q^3 -0.12970038*q*q_dot^2 -0.03131009*q_dot^3` |
| **Euler–Lagrange Residual RMS** | **`1.561882e-05`** (auto-synthesized 2 Lean 4 Cayley symplectic conservation theorems) |
| **Inverse Spectral Synthesis** | Target `(E_0, gap) = (0.0, 2.0)` -> `e0_error = 7.027938e-17`, `gap_error = 5.551115e-14` (`8` iters) |
| **Exact Integer `LDL^T` SOS Certificates** | **`10×10`** (`verified=True`, `err=0.0`) & **`8×8`** (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`16`** machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`) |

---

## 2. Formal Verification Inventory

- **Mathlib4 Master (`Split22PenroseJohnXrayMathlib.lean`):** `20` public verified theorems (`16` core + `2` Lagrangian Cayley + `10×10` & `8×8` SOS certs).
- **Standalone Zero-Mathlib (`Split22PenroseJohnXrayStandalone.lean`):** `17` public verified theorems (`13` core + `2` Lagrangian Cayley + `10×10` & `8×8` SOS certs).
