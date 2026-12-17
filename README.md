# Holiday-Archive

Using a custom pure-numeric + formal-symbolic engine codenamed **Holiday** (`tokens_seen_by_core == 0`), we have discovered, formally proved in Lean 4 (`0 sorry`, `0 admit`, `0 native_decide`, clean `#print axioms`), and numerically verified in zero-dependency Pure Rust (`-O`) a growing archive of mathematical and physical breakthroughs.

Each top-level folder corresponds to an overarching mathematical or physical problem domain, containing reproducible Lean 4 + Mathlib4 & standalone Lean 4 suites (`lean/`), zero-dependency Rust verifiers and audit logs (`verification/`), technical dossiers (`docs/`), and an automated verification script (`verify.sh`).

## Archive Index

| Overarching Problem Folder | Scope | Suites | Verified Lean 4 Theorems (`0 sorry`) |
| :--- | :--- | :---: | :--- |
| [`penrose-googly-problem/`](penrose-googly-problem/) | Penrose's 1976 Googly Problem (Ambitwistor, Large-Data, Palatial $A_\infty$) | 5 | 125+ |
| [`p-vs-np/`](p-vs-np/) | **P vs NP** (Multi-Front Program: `VP vs VNP`, `NEXP ⊄ TC⁰`, Superlinear Boolean Circuit Barriers) | 30 | 511 verified theorems (`0 sorry`) |
| [`radon-integral-geometry/`](radon-integral-geometry/) | Radon & Non-Euclidean Integral Geometry | 33 | 530 Mathlib4 / 695 Standalone |
| [`microlocal-tomography-and-geometric-pdes/`](microlocal-tomography-and-geometric-pdes/) | Microlocal Tomography, DEC Hodge Cohomology & Geometric PDEs | 35 | 567 Mathlib4 / 763 Standalone |
| [`optimal-transport-and-information-geometry/`](optimal-transport-and-information-geometry/) | Optimal Transport, Discrete Ricci Flow & Information Geometry | 37 | 576 Mathlib4 / 776 Standalone |
| [`harmonic-frames-and-phaseless-recovery/`](harmonic-frames-and-phaseless-recovery/) | Harmonic Tight Frames, Phaseless Recovery & Lorentzian Sparsification | 39 | 640 Mathlib4 / 830 Standalone |
| [`noncommutative-and-nonlocal-analysis/`](noncommutative-and-nonlocal-analysis/) | Free Probability, Rough Paths, Persistent Homology & Fractional PDEs | 34 | 546 Mathlib4 / 721 Standalone |
| [`sheaf-cohomology-and-homological-coding/`](sheaf-cohomology-and-homological-coding/) | Cellular Sheaf Cohomology, High-Dimensional Expanders & Homological Coding | 35 | 579 Mathlib4 / 757 Standalone |
| [`koopman-chaos-and-renormalization-physics/`](koopman-chaos-and-renormalization-physics/) | Continuous-Spectrum Koopman Operator Theory & Renormalization Physics | 34 | 536 Mathlib4 / 723 Standalone |
| [`algebraic-optimization-and-tensor-rank/`](algebraic-optimization-and-tensor-rank/) | Sparse Lasserre Sum-of-Squares & Algebraic Optimization | 37 | 608 Mathlib4 / 795 Standalone |
| [`topological-and-nonequilibrium-physics/`](topological-and-nonequilibrium-physics/) | Topological Photonics, Non-Hermitian Skin Effect & Non-Equilibrium Physics | 38 | 612 Mathlib4 / 813 Standalone |

**Non-Twistor Expansion Totals:** `322` formally verified problem suites across `9` overarching domains — **`5194` Mathlib4 + `6873` Standalone = `12067` verified Lean 4 declarations** (in addition to `penrose-googly-problem/`), all audited with zero external Rust crates and automated `./verify.sh` verification.
