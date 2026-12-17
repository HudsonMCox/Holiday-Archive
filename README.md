# Holiday-Archive

Formally verified **Lean 4** (`v4.36.0` Mathlib4 and standalone zero-dependency Lean 4) theorem suites paired with zero-dependency **Pure-Rust (`-O`)** numerical verifiers across mathematics and mathematical physics.

Each top-level folder corresponds to a mathematical or physical problem domain, containing Lean 4 + Mathlib4 and standalone Lean 4 modules (`lean/`), zero-dependency Rust verifiers and verification records (`verification/`), technical specifications (`docs/`), and an automated verification script (`verify.sh`).

## Archive Index

| Problem Domain | Scope | Suites | Verified Lean 4 Theorems (`0 sorry`) |
| :--- | :--- | :---: | :--- |
| [`penrose-googly-problem/`](penrose-googly-problem/) | Penrose's 1976 Googly Problem (Ambitwistor, Large-Data, Palatial $A_\infty$) | 5 | 125+ |
| [`p-vs-np/`](p-vs-np/) | **P vs NP** (Multi-Front Program: `VP vs VNP`, `NEXP ⊄ TC⁰`, Superlinear Boolean Circuit Barriers) | 37 | 623 verified theorems (`0 sorry`) |
| [`radon-integral-geometry/`](radon-integral-geometry/) | Radon & Non-Euclidean Integral Geometry | 38 | 414 Mathlib4 / 521 Standalone |
| [`microlocal-tomography-and-geometric-pdes/`](microlocal-tomography-and-geometric-pdes/) | Microlocal Tomography, DEC Hodge Cohomology & Geometric PDEs | 39 | 478 Mathlib4 / 593 Standalone |
| [`optimal-transport-and-information-geometry/`](optimal-transport-and-information-geometry/) | Optimal Transport, Discrete Ricci Flow & Information Geometry | 42 | 414 Mathlib4 / 558 Standalone |
| [`harmonic-frames-and-phaseless-recovery/`](harmonic-frames-and-phaseless-recovery/) | Harmonic Tight Frames, Phaseless Recovery & Lorentzian Sparsification | 44 | 490 Mathlib4 / 601 Standalone |
| [`noncommutative-and-nonlocal-analysis/`](noncommutative-and-nonlocal-analysis/) | Free Probability, Rough Paths, Persistent Homology & Fractional PDEs | 39 | 432 Mathlib4 / 513 Standalone |
| [`sheaf-cohomology-and-homological-coding/`](sheaf-cohomology-and-homological-coding/) | Cellular Sheaf Cohomology, High-Dimensional Expanders & Homological Coding | 40 | 545 Mathlib4 / 642 Standalone |
| [`koopman-chaos-and-renormalization-physics/`](koopman-chaos-and-renormalization-physics/) | Continuous-Spectrum Koopman Operator Theory & Renormalization Physics | 39 | 358 Mathlib4 / 474 Standalone |
| [`algebraic-optimization-and-tensor-rank/`](algebraic-optimization-and-tensor-rank/) | Sparse Lasserre Sum-of-Squares & Algebraic Optimization | 41 | 523 Mathlib4 / 626 Standalone |
| [`topological-and-nonequilibrium-physics/`](topological-and-nonequilibrium-physics/) | Topological Photonics, Non-Hermitian Skin Effect & Non-Equilibrium Physics | 40 | 455 Mathlib4 / 568 Standalone |

**Summary Across the 9 Domains Above:** `362` formally verified problem suites — **`4109` Mathlib4 + `5096` Standalone = `9205` verified Lean 4 theorems** (`0 sorry`, `0 admit`, `0 native_decide`, clean `#print axioms`), with zero external Rust dependencies and automated `./verify.sh` verification.
