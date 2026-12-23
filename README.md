# Holiday-Archive

Formally verified **Lean 4** (`v4.36.0` Mathlib4 and standalone zero-dependency Lean 4) theorem suites paired with zero-dependency **Pure-Rust (`-O`)** numerical verifiers across mathematics and mathematical physics.

Each top-level folder corresponds to a mathematical or physical problem domain, containing Lean 4 + Mathlib4 and standalone Lean 4 modules (`lean/`), zero-dependency Rust verifiers and verification records (`verification/`), technical specifications (`docs/`), and an automated verification script (`verify.sh`).

## Archive Index

| Problem Domain | Scope | Suites | Verified Lean 4 Theorems (`0 sorry`) |
| :--- | :--- | :---: | :--- |
| [`penrose-googly-problem/`](penrose-googly-problem/) | Penrose's 1976 Googly Problem (Ambitwistor, Large-Data, Palatial $A_\infty$) | 5 | 125+ |
| [`p-vs-np/`](p-vs-np/) | **P vs NP** (Multi-Front Program: `VP vs VNP`, `NEXP ⊄ TC⁰`, Superlinear Boolean Circuit Barriers) | 50 | 831 verified theorems (`0 sorry`) |
| [`dynamic-optimality/`](dynamic-optimality/) | **Dynamic Optimality Conjecture** (1D Mojette–Radon Lower Bounds, `G_BB` Half-Wilber-2 Core Density & Irreducible Single-Tree Flip Triple) | 38 | 518 verified theorems (`0 sorry`) |
| [`radon-integral-geometry/`](radon-integral-geometry/) | Radon & Non-Euclidean Integral Geometry | 70 | 961 Mathlib4 / 1033 Standalone |
| [`penrose-transform-twistor-geometry/`](penrose-transform-twistor-geometry/) | Penrose Transform & Twistor Geometry | 27 | 487 Mathlib4 / 459 Standalone |
| [`microlocal-tomography-and-geometric-pdes/`](microlocal-tomography-and-geometric-pdes/) | Microlocal Tomography, DEC Hodge Cohomology & Geometric PDEs | 43 | 517 Mathlib4 / 628 Standalone |
| [`optimal-transport-and-information-geometry/`](optimal-transport-and-information-geometry/) | Optimal Transport, Discrete Ricci Flow & Information Geometry | 47 | 467 Mathlib4 / 608 Standalone |
| [`harmonic-frames-and-phaseless-recovery/`](harmonic-frames-and-phaseless-recovery/) | Harmonic Tight Frames, Phaseless Recovery & Lorentzian Sparsification | 49 | 539 Mathlib4 / 651 Standalone |
| [`noncommutative-and-nonlocal-analysis/`](noncommutative-and-nonlocal-analysis/) | Free Probability, Rough Paths, Persistent Homology & Fractional PDEs | 44 | 481 Mathlib4 / 558 Standalone |
| [`sheaf-cohomology-and-homological-coding/`](sheaf-cohomology-and-homological-coding/) | Cellular Sheaf Cohomology, High-Dimensional Expanders & Homological Coding | 45 | 598 Mathlib4 / 695 Standalone |
| [`koopman-chaos-and-renormalization-physics/`](koopman-chaos-and-renormalization-physics/) | Continuous-Spectrum Koopman Operator Theory & Renormalization Physics | 44 | 410 Mathlib4 / 524 Standalone |
| [`algebraic-optimization-and-tensor-rank/`](algebraic-optimization-and-tensor-rank/) | Sparse Lasserre Sum-of-Squares & Algebraic Optimization | 46 | 578 Mathlib4 / 683 Standalone |
| [`topological-and-nonequilibrium-physics/`](topological-and-nonequilibrium-physics/) | Topological Photonics, Non-Hermitian Skin Effect & Non-Equilibrium Physics | 41 | 467 Mathlib4 / 578 Standalone |

**Summary Across the 10 Mathlib4+Standalone Domains Above:** `456` formally verified problem suites — **`5505` Mathlib4 + `6417` Standalone = `11922` verified Lean 4 theorems** (`0 sorry`, `0 admit`, `0 native_decide`, clean `#print axioms`), with zero external Rust dependencies and automated `./verify.sh` verification.
