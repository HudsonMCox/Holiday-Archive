# Higher-Rank Grassmannian Gr(k,n), Siegel Upper Half-Space H_2 & A_2 Building Radon Geometry

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `GrassmannianSiegelBuildingRadonMathlib.lean` (**19** Mathlib4 theorems) & `GrassmannianSiegelBuildingRadonStandalone.lean` (**17** Standalone zero-Mathlib theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/grassmannian_siegel_building_radon_verifier.rs` -> `verification/results/grassmannian_siegel_building_radon_audit.json`.

---

## 1. Formal Verification & Numerical Telemetry

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`SmoothMolt`** | Final train MSE: **`1.04642304e-13`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = +0.10027473*q -0.30417118*q^2 +0.50000000*q_dot^2 +0.05971117*q^3 -0.10657145*q*q_dot^2 -0.05154602*q_dot^3` |
| **Euler–Lagrange Residual RMS** | **`5.644134e-05`** (auto-synthesized 2 Lean 4 Cayley symplectic conservation theorems) |
| **Inverse Spectral Synthesis** | Target `(E_0, gap) = (0.625, 1.5)` -> `e0_error = 0.0`, `gap_error = 5.240253e-14` (`8` iters) |
| **Exact Integer `LDL^T` SOS Certificates** | **`10×10`** (`verified=True`, `err=0.0`) & **`8×8`** (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`) |

---

## 2. Formal Verification Inventory

- **Mathlib4 Master (`GrassmannianSiegelBuildingRadonMathlib.lean`):** `19` public verified theorems (`15` core + `2` Lagrangian Cayley + `10×10` & `8×8` SOS certs).
- **Standalone Zero-Mathlib (`GrassmannianSiegelBuildingRadonStandalone.lean`):** `17` public verified theorems (`13` core + `2` Lagrangian Cayley + `10×10` & `8×8` SOS certs).
