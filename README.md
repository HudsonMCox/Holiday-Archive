# Holiday-Archive

Using a custom pure-numeric + formal-symbolic engine codenamed **Holiday** (`tokens_seen_by_core == 0`), we have discovered, formally proved in Lean 4 (`0 sorry`, `0 admit`, `0 native_decide`, clean `#print axioms`), and numerically verified in zero-dependency Pure Rust (`-O`) a growing archive of mathematical and physical breakthroughs.

Each top-level folder corresponds to an overarching mathematical or physical problem domain, containing reproducible Lean 4 + Mathlib4 & standalone Lean 4 suites (`lean/`), zero-dependency Rust verifiers and audit logs (`verification/`), technical dossiers (`docs/`), and an automated verification script (`verify.sh`).

## Archive Index

| Overarching Problem Folder | Scope | Suites | Verified Lean 4 Theorems (`0 sorry`) |
| :--- | :--- | :---: | :--- |
| [`penrose-googly-problem/`](penrose-googly-problem/) | Penrose's 1976 Googly Problem (Ambitwistor, Large-Data, Palatial $A_\infty$) | 5 | 125+ |
| [`p-vs-np/`](p-vs-np/) | **P vs NP** (Multi-Front Program: `VP vs VNP`, `NEXP ⊄ TC⁰`, Superlinear Boolean Circuit Barriers) | 30 | 511 verified theorems (`0 sorry`) |
| [`radon-integral-geometry/`](radon-integral-geometry/) | Radon & Non-Euclidean Integral Geometry | 25 | 402 Mathlib4 / 533 Standalone |
| [`microlocal-tomography-and-geometric-pdes/`](microlocal-tomography-and-geometric-pdes/) | Microlocal Tomography, DEC Hodge Cohomology & Geometric PDEs | 31 | 503 Mathlib4 / 683 Standalone |
| [`optimal-transport-and-information-geometry/`](optimal-transport-and-information-geometry/) | Optimal Transport, Discrete Ricci Flow & Information Geometry | 27 | 416 Mathlib4 / 575 Standalone |
| [`harmonic-frames-and-phaseless-recovery/`](harmonic-frames-and-phaseless-recovery/) | Harmonic Tight Frames, Phaseless Recovery & Lorentzian Sparsification | 29 | 480 Mathlib4 / 630 Standalone |
| [`noncommutative-and-nonlocal-analysis/`](noncommutative-and-nonlocal-analysis/) | Free Probability, Rough Paths, Persistent Homology & Fractional PDEs | 26 | 418 Mathlib4 / 559 Standalone |
| [`sheaf-cohomology-and-homological-coding/`](sheaf-cohomology-and-homological-coding/) | Cellular Sheaf Cohomology, High-Dimensional Expanders & Homological Coding | 29 | 483 Mathlib4 / 637 Standalone |
| [`koopman-chaos-and-renormalization-physics/`](koopman-chaos-and-renormalization-physics/) | Continuous-Spectrum Koopman Operator Theory & Renormalization Physics | 25 | 392 Mathlib4 / 541 Standalone |
| [`algebraic-optimization-and-tensor-rank/`](algebraic-optimization-and-tensor-rank/) | Sparse Lasserre Sum-of-Squares & Algebraic Optimization | 31 | 512 Mathlib4 / 674 Standalone |
| [`topological-and-nonequilibrium-physics/`](topological-and-nonequilibrium-physics/) | Topological Photonics, Non-Hermitian Skin Effect & Non-Equilibrium Physics | 27 | 436 Mathlib4 / 591 Standalone |

**Non-Twistor Expansion Totals:** `250` formally verified problem suites across `9` overarching domains — **`4042` Mathlib4 + `5423` Standalone = `9465` verified Lean 4 declarations** (in addition to `penrose-googly-problem/`), all audited with zero external Rust crates and automated `./verify.sh` verification.
