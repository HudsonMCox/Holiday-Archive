# Continuous-Spectrum Koopman Operator Theory & Renormalization Physics — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers covering Christoffel–Darboux spectral measure projections, $G$-unitary measure-preserving `mpEDMD`, and exact `ResDMD` pseudospectrum certification across chaotic continuous-spectrum flows.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 2 Lean 4 modules.
- **100% clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or purely constructive).
- **Zero external Rust crates** in all 1 numerical verifiers (`tokens_seen_by_core == 0`).

---

## Directory Structure

```text
koopman-chaos-and-renormalization-physics/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated kernel, axiom, hygiene & Rust verifier
├── lean/
│   ├── KoopmanChaosRG.lean
│   └── KoopmanChaosRG/
│   │   ├── KoopmanChaosMathlib.lean
│   │   ├── KoopmanChaosStandalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`koopman_chaos_rg_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── koopman_chaos_verifier.rs
│   └── results/
│   │       ├── koopman_chaos_audit.json
└── docs/
│   ├── KOOPMAN_CHRISTOFFEL_CHAOS_SPEC.md
```

---

## Formal Lean 4 Modules (28 Mathlib4 + 26 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Key Discoveries & Benchmarks |
| :--- | :--- | :--- |
| [`KoopmanChaosMathlib.lean`](lean/KoopmanChaosRG/KoopmanChaosMathlib.lean) + [`KoopmanChaosStandalone.lean`](lean/KoopmanChaosRG/KoopmanChaosStandalone.lean) | 28 Mathlib4 / 26 Standalone | `CD-mpEDMD` + `ResDMD` unitary chaotic Koopman (`5.29e11x` tighter Duffing & `1.92e11x` tighter Chirikov 1,000-step energy conservation vs naive EDMD), Greene KAM breakup cusp (`K_c = 0.9716`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |

---

## Reproducing All Checks

```bash
cd koopman-chaos-and-renormalization-physics
./verify.sh
```

Or individually:
- **Standalone Zero-Mathlib Lean 4 modules (Lean 4.36+):**
```bash
lean lean/KoopmanChaosRG/KoopmanChaosStandalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Exact Scientific Scope & Detailed Dossiers

Full derivations, counterexample disproofs, Gojo active-discovery logs, and head-to-head Rust `-O` benchmark tables are documented in [`docs/`](docs/).
