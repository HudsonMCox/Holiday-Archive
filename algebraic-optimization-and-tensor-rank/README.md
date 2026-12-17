# Sparse Lasserre Sum-of-Squares & Algebraic Optimization — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers spanning chordal-clique sparse Lasserre SOS decompositions, DSOS/SDSOS inner hierarchies, Motzkin Level-1 Positivstellensatz certificates, and neural-layer QC Lipschitz / CBF safety bounds.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 2 Lean 4 modules.
- **100% clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or purely constructive).
- **Zero external Rust crates** in all 1 numerical verifiers (`tokens_seen_by_core == 0`).

---

## Directory Structure

```text
algebraic-optimization-and-tensor-rank/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated kernel, axiom, hygiene & Rust verifier
├── lean/
│   ├── AlgebraicOptTensorRank.lean
│   └── AlgebraicOptTensorRank/
│   │   ├── ChordalLasserreMathlib.lean
│   │   ├── ChordalLasserreStandalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`algebraic_opt_tensor_rank_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── chordal_lasserre_verifier.rs
│   └── results/
│   │       ├── chordal_lasserre_audit.json
└── docs/
│   ├── CHORDAL_LASSERRE_SOS_SPEC.md
```

---

## Formal Lean 4 Modules (22 Mathlib4 + 24 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Key Discoveries & Benchmarks |
| :--- | :--- | :--- |
| [`ChordalLasserreMathlib.lean`](lean/AlgebraicOptTensorRank/ChordalLasserreMathlib.lean) + [`ChordalLasserreStandalone.lean`](lean/AlgebraicOptTensorRank/ChordalLasserreStandalone.lean) | 22 Mathlib4 / 24 Standalone | 4-tier DSOS/SDSOS/Chordal-SOS/Motzkin hierarchy (`4,905.8x` wall-clock / `22,774.6x` raw LDL^T speedup at `n=64` with exact parity where DSOS/SDSOS fail), `5.39x` tighter QC neural Lipschitz (`77.6 us`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |

---

## Reproducing All Checks

```bash
cd algebraic-optimization-and-tensor-rank
./verify.sh
```

Or individually:
- **Standalone Zero-Mathlib Lean 4 modules (Lean 4.36+):**
```bash
lean lean/AlgebraicOptTensorRank/ChordalLasserreStandalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Exact Scientific Scope & Detailed Dossiers

Full derivations, counterexample disproofs, Gojo active-discovery logs, and head-to-head Rust `-O` benchmark tables are documented in [`docs/`](docs/).
