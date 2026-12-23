# Symplectic, Metaplectic & Moyal-Wigner Quantum Phase-Space Radon Tomography

**Domain:** `RadonIntegralGeometry` — Formal Lean 4 & Pure-Rust Verification Suite
**Formal Lean 4 Suites:** `SymplecticMetaplecticMoyalRadonMathlib.lean` (**19** Mathlib4 theorems) & `SymplecticMetaplecticMoyalRadonStandalone.lean` (**17** Standalone zero-Mathlib theorems) — `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.
**Pure-Rust (`-O`) Verifier:** `verification/src/bin/symplectic_metaplectic_moyal_radon_verifier.rs` -> `verification/results/symplectic_metaplectic_moyal_radon_audit.json`.

---

## 1. Formal Verification & Numerical Telemetry

| Verification Component | Verified Output |
| :--- | :--- |
| **4D Symbolic Regression Fit** | Winning family: **`RationalConservation`** | Final train MSE: **`1.77531541e-06`** |
| **Symplectic Hamiltonian Conservation** | `L(q, q_dot) = -0.15389019*q +0.56000093*q^2 +0.50000000*q_dot^2 +0.24794023*q^3 -0.48627769*q*q_dot^2 -0.82506930*q_dot^3 -0.11923051*q^4 -0.48877666*q^2*q_dot^2 +0.09387678*q*q_dot^3 +0.11024539*q_dot^4` |
| **Euler–Lagrange Residual RMS** | **`6.13184e-07`** (auto-synthesized 2 Lean 4 Cayley symplectic conservation theorems) |
| **Inverse Spectral Synthesis** | Target `(E_0, gap) = (0.5, 1.0)` -> `e0_error = 2.220446e-16`, `gap_error = 3.597123e-14` (`8` iters) |
| **Exact Integer `LDL^T` SOS Certificates** | **`10×10`** (`verified=True`, `err=0.0`) & **`8×8`** (`verified=True`, `err=0.0`) |
| **Lean 4 + Mathlib4 Kernel Theorems** | **`15`** machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`) |

---

## 2. Formal Verification Inventory

- **Mathlib4 Master (`SymplecticMetaplecticMoyalRadonMathlib.lean`):** `19` public verified theorems (`15` core + `2` Lagrangian Cayley + `10×10` & `8×8` SOS certs).
- **Standalone Zero-Mathlib (`SymplecticMetaplecticMoyalRadonStandalone.lean`):** `17` public verified theorems (`13` core + `2` Lagrangian Cayley + `10×10` & `8×8` SOS certs).
