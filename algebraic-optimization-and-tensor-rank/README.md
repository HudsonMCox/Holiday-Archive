# Sparse Lasserre Sum-of-Squares & Algebraic Optimization — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers spanning chordal-clique sparse Lasserre SOS decompositions, DSOS/SDSOS inner hierarchies, Motzkin Level-1 Positivstellensatz certificates, and neural-layer QC Lipschitz / CBF safety bounds.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 92 Lean 4 modules.
- **Clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or constructive).
- **Zero external Rust crates** in all 46 numerical verifiers.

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
│   │   ├── TensorBorderRankMathlib.lean
│   │   ├── TensorBorderRankStandalone.lean
│   │   ├── TropicalNewtonReluMathlib.lean
│   │   ├── TropicalNewtonReluStandalone.lean
│   │   ├── IsoTns2DMathlib.lean
│   │   ├── IsoTns2DStandalone.lean
│   │   ├── RiemannianMatCompMathlib.lean
│   │   ├── RiemannianMatCompStandalone.lean
│   │   ├── MinPlusNetCalcMathlib.lean
│   │   ├── MinPlusNetCalcStandalone.lean
│   │   ├── MeraScaleNetMathlib.lean
│   │   ├── MeraScaleNetStandalone.lean
│   │   ├── SubmodularLovaszMathlib.lean
│   │   ├── SubmodularLovaszStandalone.lean
│   │   ├── StiefelGrassmannMathlib.lean
│   │   ├── StiefelGrassmannStandalone.lean
│   │   ├── OptimisticMirrorGameMathlib.lean
│   │   ├── OptimisticMirrorGameStandalone.lean
│   │   ├── PositroidPluckerClusterMathlib.lean
│   │   ├── PositroidPluckerClusterStandalone.lean
│   │   ├── BirkhoffPermanentVdwMathlib.lean
│   │   ├── BirkhoffPermanentVdwStandalone.lean
│   │   ├── KnapsackBellmanFptasMathlib.lean
│   │   ├── KnapsackBellmanFptasStandalone.lean
│   │   ├── TutteChromaticPlanarMathlib.lean
│   │   ├── TutteChromaticPlanarStandalone.lean
│   │   ├── CatalanDyckMotzkinMathlib.lean
│   │   ├── CatalanDyckMotzkinStandalone.lean
│   │   ├── RamseyTuranExtremalMathlib.lean
│   │   ├── RamseyTuranExtremalStandalone.lean
│   │   ├── MaxFlowMinCutDualityMathlib.lean
│   │   ├── MaxFlowMinCutDualityStandalone.lean
│   │   ├── HallKonigBipartiteMathlib.lean
│   │   ├── HallKonigBipartiteStandalone.lean
│   │   ├── SpernerBrouwerFixedPointMathlib.lean
│   │   ├── SpernerBrouwerFixedPointStandalone.lean
│   │   ├── CayleyHamiltonJordanMathlib.lean
│   │   ├── CayleyHamiltonJordanStandalone.lean
│   │   ├── PerronCollatzWielandtMathlib.lean
│   │   ├── PerronCollatzWielandtStandalone.lean
│   │   ├── SchurComplementInertiaMathlib.lean
│   │   ├── SchurComplementInertiaStandalone.lean
│   │   ├── CourantFischerInterlacingMathlib.lean
│   │   ├── CourantFischerInterlacingStandalone.lean
│   │   ├── SylvesterLyapunovStabilityMathlib.lean
│   │   ├── SylvesterLyapunovStabilityStandalone.lean
│   │   ├── CholeskyLdlInertiaMathlib.lean
│   │   ├── CholeskyLdlInertiaStandalone.lean
│   │   ├── BellmanOptimalControlLqrMathlib.lean
│   │   ├── BellmanOptimalControlLqrStandalone.lean
│   │   ├── SvdEckartYoungLowRankMathlib.lean
│   │   ├── SvdEckartYoungLowRankStandalone.lean
│   │   ├── KarushKuhnTuckerQpMathlib.lean
│   │   ├── KarushKuhnTuckerQpStandalone.lean
│   │   ├── LegendreFenchelMoreauEnvelopeMathlib.lean
│   │   ├── LegendreFenchelMoreauEnvelopeStandalone.lean
│   │   ├── KreinMilmanExtremePointsMathlib.lean
│   │   ├── KreinMilmanExtremePointsStandalone.lean
│   │   ├── HadamardFischerDetBoundMathlib.lean
│   │   ├── HadamardFischerDetBoundStandalone.lean
│   │   ├── MarchenkoPasturRandomMatrixMathlib.lean
│   │   ├── MarchenkoPasturRandomMatrixStandalone.lean
│   │   ├── GershgorinBauerFikeSpecMathlib.lean
│   │   ├── GershgorinBauerFikeSpecStandalone.lean
│   │   ├── SemicircleFreeConvolutionMathlib.lean
│   │   ├── SemicircleFreeConvolutionStandalone.lean
│   │   ├── LanczosKrylovTridiagMathlib.lean
│   │   ├── LanczosKrylovTridiagStandalone.lean
│   │   ├── GinibreCircularLawMatrixMathlib.lean
│   │   ├── GinibreCircularLawMatrixStandalone.lean
│   │   ├── GordonMinmaxGaussianMathlib.lean
│   │   ├── GordonMinmaxGaussianStandalone.lean
│   │   ├── HallMarriageBipartiteMathlib.lean
│   │   ├── HallMarriageBipartiteStandalone.lean
│   │   ├── SchauderBrouwerFixedPtMathlib.lean
│   │   ├── SchauderBrouwerFixedPtStandalone.lean
│   │   ├── SauerShelahVcDimMathlib.lean
│   │   ├── SauerShelahVcDimStandalone.lean
│   │   ├── TuttePolyChromaticMathlib.lean
│   │   ├── TuttePolyChromaticStandalone.lean
│   │   ├── PolyaBurnsideEnumMathlib.lean
│   │   ├── PolyaBurnsideEnumStandalone.lean
│   │   ├── SchurColoringSumMathlib.lean
│   │   ├── SchurColoringSumStandalone.lean
│   │   ├── KruskalMatroidGreedyMathlib.lean
│   │   ├── KruskalMatroidGreedyStandalone.lean
│   │   ├── MengerVertexConnectivityMathlib.lean
│   │   ├── MengerVertexConnectivityStandalone.lean
│   │   ├── TuttePerfectMatchingMathlib.lean
│   │   ├── TuttePerfectMatchingStandalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`algebraic_opt_tensor_rank_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── chordal_lasserre_verifier.rs
│   │       ├── tensor_border_rank_verifier.rs
│   │       ├── tropical_newton_relu_verifier.rs
│   │       ├── isotns_2d_verifier.rs
│   │       ├── riemannian_matcomp_verifier.rs
│   │       ├── minplus_netcalc_verifier.rs
│   │       ├── mera_scale_net_verifier.rs
│   │       ├── submodular_lovasz_verifier.rs
│   │       ├── stiefel_grassmann_verifier.rs
│   │       ├── optimistic_mirror_game_verifier.rs
│   │       ├── positroid_plucker_cluster_verifier.rs
│   │       ├── birkhoff_permanent_vdw_verifier.rs
│   │       ├── knapsack_bellman_fptas_verifier.rs
│   │       ├── tutte_chromatic_planar_verifier.rs
│   │       ├── catalan_dyck_motzkin_verifier.rs
│   │       ├── ramsey_turan_extremal_verifier.rs
│   │       ├── max_flow_min_cut_verifier.rs
│   │       ├── hall_konig_bipartite_verifier.rs
│   │       ├── sperner_brouwer_fixed_point_verifier.rs
│   │       ├── cayley_hamilton_jordan_verifier.rs
│   │       ├── perron_collatz_wielandt_verifier.rs
│   │       ├── schur_complement_inertia_verifier.rs
│   │       ├── courant_fischer_interlacing_verifier.rs
│   │       ├── sylvester_lyapunov_stability_verifier.rs
│   │       ├── cholesky_ldl_inertia_verifier.rs
│   │       ├── bellman_lqr_riccati_verifier.rs
│   │       ├── svd_eckart_young_verifier.rs
│   │       ├── karush_kuhn_tucker_qp_verifier.rs
│   │       ├── legendre_fenchel_moreau_verifier.rs
│   │       ├── krein_milman_extreme_points_verifier.rs
│   │       ├── hadamard_fischer_det_verifier.rs
│   │       ├── marchenko_pastur_rmt_verifier.rs
│   │       ├── bauer_fike_nonnormal_verifier.rs
│   │       ├── semicircle_free_conv_verifier.rs
│   │       ├── lanczos_krylov_tridiag_verifier.rs
│   │       ├── ginibre_circular_law_verifier.rs
│   │       ├── gordon_minmax_gaussian_verifier.rs
│   │       ├── hall_marriage_bipartite_verifier.rs
│   │       ├── schauder_brouwer_fixed_pt_verifier.rs
│   │       ├── sauer_shelah_vc_dim_verifier.rs
│   │       ├── tutte_poly_chromatic_verifier.rs
│   │       ├── polya_burnside_enum_verifier.rs
│   │       ├── schur_coloring_sum_verifier.rs
│   │       ├── kruskal_matroid_greedy_verifier.rs
│   │       ├── menger_vertex_connectivity_verifier.rs
│   │       ├── tutte_perfect_matching_verifier.rs
│   └── results/
│   │       ├── chordal_lasserre_audit.json
│   │       ├── tensor_border_rank_audit.json
│   │       ├── tropical_newton_relu_audit.json
│   │       ├── isotns_2d_audit.json
│   │       ├── riemannian_matcomp_audit.json
│   │       ├── minplus_netcalc_audit.json
│   │       ├── mera_scale_net_audit.json
│   │       ├── submodular_lovasz_audit.json
│   │       ├── stiefel_grassmann_audit.json
│   │       ├── optimistic_mirror_game_audit.json
│   │       ├── positroid_plucker_cluster_audit.json
│   │       ├── birkhoff_permanent_vdw_audit.json
│   │       ├── knapsack_bellman_fptas_audit.json
│   │       ├── tutte_chromatic_planar_audit.json
│   │       ├── catalan_dyck_motzkin_audit.json
│   │       ├── ramsey_turan_extremal_audit.json
│   │       ├── max_flow_min_cut_audit.json
│   │       ├── hall_konig_bipartite_audit.json
│   │       ├── sperner_brouwer_fixed_point_audit.json
│   │       ├── cayley_hamilton_jordan_audit.json
│   │       ├── perron_collatz_wielandt_audit.json
│   │       ├── schur_complement_inertia_audit.json
│   │       ├── courant_fischer_interlacing_audit.json
│   │       ├── sylvester_lyapunov_stability_audit.json
│   │       ├── cholesky_ldl_inertia_audit.json
│   │       ├── bellman_lqr_riccati_audit.json
│   │       ├── svd_eckart_young_audit.json
│   │       ├── karush_kuhn_tucker_qp_audit.json
│   │       ├── legendre_fenchel_moreau_audit.json
│   │       ├── krein_milman_extreme_points_audit.json
│   │       ├── hadamard_fischer_det_audit.json
│   │       ├── marchenko_pastur_rmt_audit.json
│   │       ├── bauer_fike_nonnormal_audit.json
│   │       ├── semicircle_free_conv_audit.json
│   │       ├── lanczos_krylov_tridiag_audit.json
│   │       ├── ginibre_circular_law_audit.json
│   │       ├── gordon_minmax_gaussian_audit.json
│   │       ├── hall_marriage_bipartite_audit.json
│   │       ├── schauder_brouwer_fixed_pt_audit.json
│   │       ├── sauer_shelah_vc_dim_audit.json
│   │       ├── tutte_poly_chromatic_audit.json
│   │       ├── polya_burnside_enum_audit.json
│   │       ├── schur_coloring_sum_audit.json
│   │       ├── kruskal_matroid_greedy_audit.json
│   │       ├── menger_vertex_connectivity_audit.json
│   │       ├── tutte_perfect_matching_audit.json
└── docs/
│   ├── CHORDAL_LASSERRE_SOS_SPEC.md
│   ├── STABLE_BORDER_RANK_MATMUL_SPEC.md
│   ├── TROPICAL_NEWTON_RELU_SPEC.md
│   ├── ISOTNS_2D_TENSOR_NET_SPEC.md
│   ├── RIEMANNIAN_MATCOMP_BRDF_SPEC.md
│   ├── MINPLUS_NETCALC_FABRIC_SPEC.md
│   ├── MERA_SCALE_NET_SPEC.md
│   ├── SUBMODULAR_LOVASZ_SFM_SPEC.md
│   ├── STIEFEL_GRASSMANN_OPT_SPEC.md
│   ├── OPTIMISTIC_MIRROR_GAME_SPEC.md
│   ├── POSITROID_PLUCKER_CLUSTER_SPEC.md
│   ├── BIRKHOFF_PERMANENT_VDW_SPEC.md
│   ├── KNAPSACK_BELLMAN_FPTAS_SPEC.md
│   ├── TUTTE_CHROMATIC_PLANAR_SPEC.md
│   ├── CATALAN_DYCK_MOTZKIN_SPEC.md
│   ├── RAMSEY_TURAN_EXTREMAL_SPEC.md
│   ├── MAX_FLOW_MIN_CUT_DUALITY_SPEC.md
│   ├── HALL_KONIG_BIPARTITE_SPEC.md
│   ├── SPERNER_BROUWER_FIXED_POINT_SPEC.md
│   ├── CAYLEY_HAMILTON_JORDAN_SPEC.md
│   ├── PERRON_COLLATZ_WIELANDT_SPEC.md
│   ├── SCHUR_COMPLEMENT_INERTIA_SPEC.md
│   ├── COURANT_FISCHER_INTERLACING_SPEC.md
│   ├── SYLVESTER_LYAPUNOV_STABILITY_SPEC.md
│   ├── CHOLESKY_LDL_INERTIA_SPEC.md
│   ├── BELLMAN_LQR_RICCATI_SPEC.md
│   ├── SVD_ECKART_YOUNG_SPEC.md
│   ├── KARUSH_KUHN_TUCKER_QP_SPEC.md
│   ├── LEGENDRE_FENCHEL_MOREAU_SPEC.md
│   ├── KREIN_MILMAN_EXTREME_POINTS_SPEC.md
│   ├── HADAMARD_FISCHER_DET_BOUND_SPEC.md
│   ├── MARCHENKO_PASTUR_RANDOM_MATRIX_SPEC.md
│   ├── GERSHGORIN_BAUER_FIKE_SPEC.md
│   ├── SEMICIRCLE_FREE_CONVOLUTION_SPEC.md
│   ├── LANCZOS_KRYLOV_TRIDIAG_SPEC.md
│   ├── GINIBRE_CIRCULAR_LAW_MATRIX_SPEC.md
│   ├── GORDON_MINMAX_GAUSSIAN_SPEC.md
│   ├── HALL_MARRIAGE_BIPARTITE_SPEC.md
│   ├── SCHAUDER_BROUWER_FIXED_PT_SPEC.md
│   ├── SAUER_SHELAH_VC_DIM_SPEC.md
│   ├── TUTTE_POLY_CHROMATIC_SPEC.md
│   ├── POLYA_BURNSIDE_ENUM_SPEC.md
│   ├── SCHUR_COLORING_SUM_SPEC.md
│   ├── KRUSKAL_MATROID_GREEDY_SPEC.md
│   ├── MENGER_VERTEX_CONNECTIVITY_SPEC.md
│   ├── TUTTE_PERFECT_MATCHING_SPEC.md
```

---

## Formal Lean 4 Modules (578 Mathlib4 + 683 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Scope & Numerical Verification |
| :--- | :--- | :--- |
| [`ChordalLasserreMathlib.lean`](lean/AlgebraicOptTensorRank/ChordalLasserreMathlib.lean) + [`ChordalLasserreStandalone.lean`](lean/AlgebraicOptTensorRank/ChordalLasserreStandalone.lean) | 22 Mathlib4 / 22 Standalone | 4-tier DSOS/SDSOS/Chordal-SOS/Motzkin hierarchy (`4,905.8x` wall-clock / `22,774.6x` raw LDL^T speedup at `n=64` with exact parity where DSOS/SDSOS fail), `5.39x` tighter QC neural Lipschitz (`77.6 us`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`TensorBorderRankMathlib.lean`](lean/AlgebraicOptTensorRank/TensorBorderRankMathlib.lean) + [`TensorBorderRankStandalone.lean`](lean/AlgebraicOptTensorRank/TensorBorderRankStandalone.lean) | 24 Mathlib4 / 20 Standalone | Dyadic diagonal-torus equilibration (`14,787.4x` lower FP16 error on Laderman 23-mul `3x3`, `53.6x` on `8x8` Strassen), Bini-5 border-rank guard (`1,409.9x` gain), exact W-state rank >= 3 syzygy, `10x10` + `8x8` SOS certs. |
| [`TropicalNewtonReluMathlib.lean`](lean/AlgebraicOptTensorRank/TropicalNewtonReluMathlib.lean) + [`TropicalNewtonReluStandalone.lean`](lean/AlgebraicOptTensorRank/TropicalNewtonReluStandalone.lean) | 17 Mathlib4 / 20 Standalone | Exact ReLU-to-tropical-rational compiler (`1.42e-14`), upper-hull Newton-polytope pruner (`71.88%` pruned / `3.56x` smaller with exact `0.0` error vs `1.076` L1 magnitude error), zero-mul Karp tropical eigensolver (`1.78e-15`), `10x10` + `8x8` SOS certs. |
| [`IsoTns2DMathlib.lean`](lean/AlgebraicOptTensorRank/IsoTns2DMathlib.lean) + [`IsoTns2DStandalone.lean`](lean/AlgebraicOptTensorRank/IsoTns2DStandalone.lean) | 20 Mathlib4 / 22 Standalone | 2D isometric tensor networks (`isoTNS`) collapsing `#P`-hard PEPS contraction to exact $O(d\chi^4)$ (`4.44e-16` parity, `1,121x–1,780x` faster), Moses Move + Rényi-2 Givens disentangler (`10.16x` splitting error cut), `64x64` area-law lightmaps (`17.09x` vs Snake-MPS, `10.57x` vs 2D SVD at fewer params), `10x10` + `8x8` + two `6x6` SOS certs. |
| [`RiemannianMatCompMathlib.lean`](lean/AlgebraicOptTensorRank/RiemannianMatCompMathlib.lean) + [`RiemannianMatCompStandalone.lean`](lean/AlgebraicOptTensorRank/RiemannianMatCompStandalone.lean) | 26 Mathlib4 / 19 Standalone | Zero-dense-SVD Vandereycken Riemannian-CG on fixed-rank manifold $\mathcal{M}_r$ (`3.66e-11` rel err, `220.40 dB` PSNR in `3.27 ms` — `36.6x` faster & `+196.17 dB` over dense SVT on `48x48`; `106.95 dB` at `< 10%` samples on `128x128`), Candès–Recht incoherence guard, `10x10` + `8x8` + `6x6` SOS certs. |
| [`MinPlusNetCalcMathlib.lean`](lean/AlgebraicOptTensorRank/MinPlusNetCalcMathlib.lean) + [`MinPlusNetCalcStandalone.lean`](lean/AlgebraicOptTensorRank/MinPlusNetCalcStandalone.lean) | 19 Mathlib4 / 20 Standalone | Min-plus dioid inf-convolution (`3.55e-15` parity) & Pay-Bursts-Only-Once (PBOO) multi-fabric 120-FPS certifier (`5.43 ms` vs `5.41 ms` adversarial sim, `3.23x` tighter on 5-fabric / `5.21x` tighter on 8-hop pipelines where naive bounds falsely fail 120 FPS; `0/40` soundness violations), `10x10` + `8x8` SOS certs. |
| [`MeraScaleNetMathlib.lean`](lean/AlgebraicOptTensorRank/MeraScaleNetMathlib.lean) + [`MeraScaleNetStandalone.lean`](lean/AlgebraicOptTensorRank/MeraScaleNetStandalone.lean) | 20 Mathlib4 / 22 Standalone | Binary Multiscale Entanglement Renormalization Ansatz (`MERA`) exact $O(\log N)$ causal-cone contraction (`2.25e-15` parity vs `2^16 = 65,536` full statevector at `166.0x` speedup, `3.89e-16` at `N=8`, `1.18e-16` unitarity), disentangled critical power-law (`Delta=1/8`) cutting detail energy `4.25x` vs plain TTN (`0.00e0` norm err), `10x10` + `8x8` + two `6x6` SOS certs. |
| [`SubmodularLovaszMathlib.lean`](lean/AlgebraicOptTensorRank/SubmodularLovaszMathlib.lean) + [`SubmodularLovaszStandalone.lean`](lean/AlgebraicOptTensorRank/SubmodularLovaszStandalone.lean) | 16 Mathlib4 / 17 Standalone | Exact Submodular Function Minimization (`SFM`) via Lovász Choquet extension (`0/100` convexity violations, `4.44e-16` corner parity) & Fujishige–Wolfe Min-Norm-Point (`0.000e0–5.68e-14` duality gap across `n=16, 32, 64` vs Greedy trapped at `0.0`), `out-of-sample ROC-AUC = 0.9678`, `14/14` live proofs, `10x10` + `8x8` + `6x6` SOS certs. |
| [`StiefelGrassmannMathlib.lean`](lean/AlgebraicOptTensorRank/StiefelGrassmannMathlib.lean) + [`StiefelGrassmannStandalone.lean`](lean/AlgebraicOptTensorRank/StiefelGrassmannStandalone.lean) | 16 Mathlib4 / 16 Standalone | Zero-QR Wen–Yin `2p x 2p` Cayley retraction on `St(128, 8)` (`4.05e-14` orthogonality drift = `4.24e12x` tighter than Periodic-QR, `9.5x` smaller Brockett gap vs `3.53e38` Euclidean blowup), Grassmannian Karcher mean on `Gr(64, 4)` (`8.0x` lower geodesic err, `5.68e-15` drift), `10x10` + `8x8` + `6x6` SOS certs. |
| [`OptimisticMirrorGameMathlib.lean`](lean/AlgebraicOptTensorRank/OptimisticMirrorGameMathlib.lean) + [`OptimisticMirrorGameStandalone.lean`](lean/AlgebraicOptTensorRank/OptimisticMirrorGameStandalone.lean) | 13 Mathlib4 / 20 Standalone | Algorithmic Game Theory: Optimistic Mirror Descent (`OMD`) / Extragradient exact $1 - \eta^2 + \eta^4$ Lyapunov contraction (`1.0579e-2` vs Vanilla GDA explosion `1.0173e2`, `0` violations), RPS simplex Optimistic MWU (`KL = 1.253e-4` = `5.1e4x` closer than Vanilla MWU `6.3618`), $\eta > 1$ divergence wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`PositroidPluckerClusterMathlib.lean`](lean/AlgebraicOptTensorRank/PositroidPluckerClusterMathlib.lean) + [`PositroidPluckerClusterStandalone.lean`](lean/AlgebraicOptTensorRank/PositroidPluckerClusterStandalone.lean) | 14 Mathlib4 / 20 Standalone | Positive Grassmannian $\mathrm{Gr}_{+}(2, 5)$ 3-term Plücker positroids & subtraction-free cluster mutations (`0` positivity/mutation violations across `500` matrices $\times 10$ minors $\times 5$ relations, `max_rel_err = 2.023e-15`), Type-$A_2$ pentagonal period-5 Laurent periodicity (`4.441e-16`), sign-flip wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`BirkhoffPermanentVdwMathlib.lean`](lean/AlgebraicOptTensorRank/BirkhoffPermanentVdwMathlib.lean) + [`BirkhoffPermanentVdwStandalone.lean`](lean/AlgebraicOptTensorRank/BirkhoffPermanentVdwStandalone.lean) | 14 Mathlib4 / 17 Standalone | Egorychev–Falikman / van der Waerden permanent theorem on Birkhoff polytope (`0/200` violations across random $6\times 6$ doubly stochastic matrices, uniform $J_6/6$ Ryser permanent `err = 6.94e-17`), row-only stochastic zero-permanent wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KnapsackBellmanFptasMathlib.lean`](lean/AlgebraicOptTensorRank/KnapsackBellmanFptasMathlib.lean) + [`KnapsackBellmanFptasStandalone.lean`](lean/AlgebraicOptTensorRank/KnapsackBellmanFptasStandalone.lean) | 9 Mathlib4 / 17 Standalone | 0–1 Knapsack exact Bellman DP (`OPT = 254` vs Dantzig LP `255.0811` and Greedy `253`), FPTAS $(1-\varepsilon)$-approximation certifying exact rounding bound at $\varepsilon = 0.05$, adversarial `50x` Greedy boundary counterexample (`2` vs `100`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`TutteChromaticPlanarMathlib.lean`](lean/AlgebraicOptTensorRank/TutteChromaticPlanarMathlib.lean) + [`TutteChromaticPlanarStandalone.lean`](lean/AlgebraicOptTensorRank/TutteChromaticPlanarStandalone.lean) | 16 Mathlib4 / 18 Standalone | Chromatic polynomial deletion–contraction (`P(K_4, 4) = 24`, `P(C_5, 2) = 0, P(C_5, 3) = 30`, `P(K_{3,3}, 2) = 2`), all 5 Platonic polyhedra Euler $V - E + F = 2$ & $E \le 3V - 6$ (`0` violations), Kuratowski $K_5$ (`E = 10 > 9`) & triangle-free $K_{3,3}$ (`E = 9 > 8`) non-planar walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`CatalanDyckMotzkinMathlib.lean`](lean/AlgebraicOptTensorRank/CatalanDyckMotzkinMathlib.lean) + [`CatalanDyckMotzkinStandalone.lean`](lean/AlgebraicOptTensorRank/CatalanDyckMotzkinStandalone.lean) | 15 Mathlib4 / 17 Standalone | Catalan numbers & Andre ballot reflection (`0` violations across brute-force Dyck `n=1..8`, `1,430` out of `12,870` at `n=8` = exact `9x` ballot ratio), simultaneous Hankel unimodularity `det(C_{i+j}) = det(C_{i+j+1}) = 1` (`m=1..6`), reflection (`11,440` invalid = `88.89%`) & ballot-tie (`0.0000`) wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`RamseyTuranExtremalMathlib.lean`](lean/AlgebraicOptTensorRank/RamseyTuranExtremalMathlib.lean) + [`RamseyTuranExtremalStandalone.lean`](lean/AlgebraicOptTensorRank/RamseyTuranExtremalStandalone.lean) | 14 Mathlib4 / 15 Standalone | Mantel & Turan extremal graph bounds ($T(10, 2) = K_{5,5}$ `E = 25`, `0` triangles -> `E = 26` forces `5` triangles; $T(12, 3)$ `E = 48`), exhaustive Ramsey $R(3, 3) = 6$ across ALL `32,768/32,768` 2-colorings of $K_6$ (`0` exceptions), $C_5$ lower-bound wall proving $R(3, 3) > 5$, `10x10` + `8x8` + `6x6` SOS certs. |
| [`MaxFlowMinCutDualityMathlib.lean`](lean/AlgebraicOptTensorRank/MaxFlowMinCutDualityMathlib.lean) + [`MaxFlowMinCutDualityStandalone.lean`](lean/AlgebraicOptTensorRank/MaxFlowMinCutDualityStandalone.lean) | 15 Mathlib4 / 16 Standalone | Ford–Fulkerson / Edmonds–Karp Max-Flow Min-Cut strong duality (CLRS 6-node `23 == 23` across all `16` cuts; `0/100` violations on random 7-node flow networks), internal bottleneck wall (src `29`, snk `24`, yet internal cut caps flow at `23`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HallKonigBipartiteMathlib.lean`](lean/AlgebraicOptTensorRank/HallKonigBipartiteMathlib.lean) + [`HallKonigBipartiteStandalone.lean`](lean/AlgebraicOptTensorRank/HallKonigBipartiteStandalone.lean) | 13 Mathlib4 / 15 Standalone | Hall's Marriage Theorem & König–Ore bipartite duality (3-regular $n=12$: `0` Hall deficiency across all `4,095` subsets, `|M|=|C|=12`; `24/24` exact König & Ore parity on `10x10` sweep; 4-regular 1-factorization `32` edges), Hall-deficient wall (`|S|=5, |N(S)|=3 => |M| <= 6 < 8`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SpernerBrouwerFixedPointMathlib.lean`](lean/AlgebraicOptTensorRank/SpernerBrouwerFixedPointMathlib.lean) + [`SpernerBrouwerFixedPointStandalone.lean`](lean/AlgebraicOptTensorRank/SpernerBrouwerFixedPointStandalone.lean) | 13 Mathlib4 / 15 Standalone | 2D Sperner's Lemma (`50/50` odd rainbow counts `[41, 73]` on $T_{16}$) & constructive Brouwer fixed point on $\Delta^2$ (`N=64` rainbow centroid polished to `5.55e-17`), discontinuous jump wall (`min |g(x) - x| = 0.500000` => zero fixed points), `10x10` + `8x8` + `6x6` SOS certs. |
| [`CayleyHamiltonJordanMathlib.lean`](lean/AlgebraicOptTensorRank/CayleyHamiltonJordanMathlib.lean) + [`CayleyHamiltonJordanStandalone.lean`](lean/AlgebraicOptTensorRank/CayleyHamiltonJordanStandalone.lean) | 11 Mathlib4 / 15 Standalone | Cayley–Hamilton theorem via Faddeev–LeVerrier (`0/50` viol on random `4x4`, `max ||p_A(A)|| = 2.84e-14`; algebraic matrix inverse `4.58e-16`), defective Jordan nilpotent ($N_4^3 = 1 \ne 0 = N_4^4$) & `5.0x` secular shear $J_2(2)^{10} = [[1024, 5120], [0, 1024]]$ wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`PerronCollatzWielandtMathlib.lean`](lean/AlgebraicOptTensorRank/PerronCollatzWielandtMathlib.lean) + [`PerronCollatzWielandtStandalone.lean`](lean/AlgebraicOptTensorRank/PerronCollatzWielandtStandalone.lean) | 6 Mathlib4 / 11 Standalone | Perron–Frobenius positive dominance & Collatz–Wielandt min–max sandwich (`rho = 5.106089`, res `2.22e-16`, `0/200` CW viol, `0/50` Frobenius row-sum viol, eigen spread `8.88e-16`), imprimitive 3-cycle $P_3$ non-convergence wall (`||P_3^(k+1) x0 - P_3^k x0|| = sqrt(2)` after `1,000` steps), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SchurComplementInertiaMathlib.lean`](lean/AlgebraicOptTensorRank/SchurComplementInertiaMathlib.lean) + [`SchurComplementInertiaStandalone.lean`](lean/AlgebraicOptTensorRank/SchurComplementInertiaStandalone.lean) | 9 Mathlib4 / 12 Standalone | Schur complement determinant factorization & PSD equivalence across `50` random `6x6` SPD block matrices (`max_rel_det_err = 1.287e-15`, `0/50` SPD viol), indefinite block wall ($A = D = I_2, B = 2 I_2$: $\det M = +9 > 0$, yet $S = -3 I_2 \prec 0$ with witness $x^T M x = -2 < 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`CourantFischerInterlacingMathlib.lean`](lean/AlgebraicOptTensorRank/CourantFischerInterlacingMathlib.lean) + [`CourantFischerInterlacingStandalone.lean`](lean/AlgebraicOptTensorRank/CourantFischerInterlacingStandalone.lean) | 7 Mathlib4 / 11 Standalone | Courant–Fischer min–max variational principle (`max_cf_err = 8.882e-16`), strict Cauchy interlacing across all 5 principal `4x4` submatrices (`min_margin = 0.00419`), Weyl rank-1 trace shift (`4.885e-15`), non-normal defective shear (`+6.0` FOV overshoot & `464.16x` Puiseux split) wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SylvesterLyapunovStabilityMathlib.lean`](lean/AlgebraicOptTensorRank/SylvesterLyapunovStabilityMathlib.lean) + [`SylvesterLyapunovStabilityStandalone.lean`](lean/AlgebraicOptTensorRank/SylvesterLyapunovStabilityStandalone.lean) | 11 Mathlib4 / 13 Standalone | Continuous-time Lyapunov equation $A^T P + P A = -Q$ for Hurwitz system (`res = 0.000e0`, exact $P = \frac{1}{4}[[5,1],[1,1]]$, $\det P = 1/4$, `0/500` energy-decay viol, deriv err `8.882e-16`), unstable RHP pole wall ($\det P_u = -1/4 < 0$ indefinite, trajectory blows up to `300.68`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`CholeskyLdlInertiaMathlib.lean`](lean/AlgebraicOptTensorRank/CholeskyLdlInertiaMathlib.lean) + [`CholeskyLdlInertiaStandalone.lean`](lean/AlgebraicOptTensorRank/CholeskyLdlInertiaStandalone.lean) | 10 Mathlib4 / 11 Standalone | Exact Cholesky $A = L L^T$ & $L D L^T$ inertia factorization on SPD systems with Sylvester leading-minor positivity & determinant identity, indefinite negative-pivot Cholesky breakdown wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`BellmanOptimalControlLqrMathlib.lean`](lean/AlgebraicOptTensorRank/BellmanOptimalControlLqrMathlib.lean) + [`BellmanOptimalControlLqrStandalone.lean`](lean/AlgebraicOptTensorRank/BellmanOptimalControlLqrStandalone.lean) | 6 Mathlib4 / 11 Standalone | Infinite-horizon LQR Bellman dynamic programming & algebraic Riccati fixed point ($P > 0$, closed-loop Schur stabilization & exact quadratic cost optimality), uncontrollable unstable mode Riccati divergence wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SvdEckartYoungLowRankMathlib.lean`](lean/AlgebraicOptTensorRank/SvdEckartYoungLowRankMathlib.lean) + [`SvdEckartYoungLowRankStandalone.lean`](lean/AlgebraicOptTensorRank/SvdEckartYoungLowRankStandalone.lean) | 6 Mathlib4 / 12 Standalone | Exact SVD Eckart–Young–Mirsky optimal low-rank approximation in Frobenius & spectral norms ($\lVert A - A_k \rVert_F^2 = \sum_{i>k} \sigma_i^2$, $\lVert A - A_k \rVert_2 = \sigma_{k+1}$), suboptimal non-SVD rank-$k$ projection wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KarushKuhnTuckerQpMathlib.lean`](lean/AlgebraicOptTensorRank/KarushKuhnTuckerQpMathlib.lean) + [`KarushKuhnTuckerQpStandalone.lean`](lean/AlgebraicOptTensorRank/KarushKuhnTuckerQpStandalone.lean) | 13 Mathlib4 / 15 Standalone | Convex QP Karush–Kuhn–Tucker (`KKT`) stationarity, complementary slackness & exact Slater strong duality ($p^{\ast} = d^{\ast} = 2$ at $(2, 1), \lambda^{\ast} = 2$), non-convex $-x^2$ stationary saddle/local-max trap wall (`gap = 1.0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LegendreFenchelMoreauEnvelopeMathlib.lean`](lean/AlgebraicOptTensorRank/LegendreFenchelMoreauEnvelopeMathlib.lean) + [`LegendreFenchelMoreauEnvelopeStandalone.lean`](lean/AlgebraicOptTensorRank/LegendreFenchelMoreauEnvelopeStandalone.lean) | 11 Mathlib4 / 11 Standalone | Exact Moreau decomposition & Huber envelope identity (`0.000e0` err, `0/10,201` firm non-expansiveness viol), non-convex double-well $(x^2 - 1)^2$ wall (Fenchel biconjugate gap `1.0` at $x = 0$, multi-valued prox jump $\sqrt{2} = 1.4142$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KreinMilmanExtremePointsMathlib.lean`](lean/AlgebraicOptTensorRank/KreinMilmanExtremePointsMathlib.lean) + [`KreinMilmanExtremePointsStandalone.lean`](lean/AlgebraicOptTensorRank/KreinMilmanExtremePointsStandalone.lean) | 5 Mathlib4 / 11 Standalone | Krein–Milman hull recovery (`2.776e-17`) & Bauer Maximum Principle on 3D octahedron (`0/1,561` viol, exact vertex max `8.59`, strict interior gap `1.25`), non-compact $(0, 1)$ empty-extreme-set & disk interior convex-minimum (`0` vs `1`) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`HadamardFischerDetBoundMathlib.lean`](lean/AlgebraicOptTensorRank/HadamardFischerDetBoundMathlib.lean) + [`HadamardFischerDetBoundStandalone.lean`](lean/AlgebraicOptTensorRank/HadamardFischerDetBoundStandalone.lean) | 14 Mathlib4 / 17 Standalone | Hadamard determinant inequality saturated by Sylvester $H_4$ (`det = 16`, $16^2 = 4^4 = 256$, slack `0`) & Fischer SPD block inequality (`det A = 209 < 15 * 15 = 225`, strict gap `16`), symmetric indefinite violation wall (`det M = 25 > (-1)*(-1) = 1`, exceeding Fischer block product by `+24` while saturating Hadamard $25^2 = 5^4$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`MarchenkoPasturRandomMatrixMathlib.lean`](lean/AlgebraicOptTensorRank/MarchenkoPasturRandomMatrixMathlib.lean) + [`MarchenkoPasturRandomMatrixStandalone.lean`](lean/AlgebraicOptTensorRank/MarchenkoPasturRandomMatrixStandalone.lean) | 6 Mathlib4 / 13 Standalone | Marchenko–Pastur free-probability bulk spectral law ($\gamma=1/4$, edges `[0.25, 2.25]`, Narayana moments $m_1..m_4$ err `1.78e-15`, BBP critical attachment err `0.000e0`), rank-1 BBP spike escape wall ($\theta=3.0 > 0.5 \implies \lambda_{\mathrm{BBP}} = 13/3$ err `0.000e0`, escape gap `25/12`, overlap$^2 = 35/39$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GershgorinBauerFikeSpecMathlib.lean`](lean/AlgebraicOptTensorRank/GershgorinBauerFikeSpecMathlib.lean) + [`GershgorinBauerFikeSpecStandalone.lean`](lean/AlgebraicOptTensorRank/GershgorinBauerFikeSpecStandalone.lean) | 7 Mathlib4 / 13 Standalone | Bauer–Fike eigenvalue perturbation theorem (normal $\kappa=1$ shift `2.0e-9 <= 1e-4`; non-normal shear $\kappa=10.91$ shift `3.0e-4 <= 1.09e-3`), defective $6\times 6$ Jordan block $J_6$ wall ($\varepsilon = 10^{-6} \implies \lvert \lambda_k\rvert = 0.1$, `char_err = 1.30e-21`, `100,000x` amplification), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SemicircleFreeConvolutionMathlib.lean`](lean/AlgebraicOptTensorRank/SemicircleFreeConvolutionMathlib.lean) + [`SemicircleFreeConvolutionStandalone.lean`](lean/AlgebraicOptTensorRank/SemicircleFreeConvolutionStandalone.lean) | 11 Mathlib4 / 16 Standalone | Semicircle law Catalan even moments $C_0..C_5 = [1,1,2,5,14,42]$ (`max_err = 9.95e-14`, odd residual `1.93e-17`) & non-crossing vs crossing 4th-moment gap (`m4_free = 8` vs `m4_class = 10`), classical vs free convolution support-edge wall ($4.0$ vs $2\sqrt{2}$, `+41.421%` overestimate), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LanczosKrylovTridiagMathlib.lean`](lean/AlgebraicOptTensorRank/LanczosKrylovTridiagMathlib.lean) + [`LanczosKrylovTridiagStandalone.lean`](lean/AlgebraicOptTensorRank/LanczosKrylovTridiagStandalone.lean) | 9 Mathlib4 / 12 Standalone | Lanczos Krylov tridiagonalization on $16\times 16$ SPD matrix (reorthogonalized `orth_err = 5.54e-16`, `fact_err = 2.88e-14`, `lam1_err = 2.84e-14`, `lam2_err = 2.57e-11`), Paige finite-precision ghost-eigenvalue wall without reorthogonalization (`orth_loss = 6.000`, spawns `4` duplicate copies of simple $\lambda_1 = 100$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GinibreCircularLawMatrixMathlib.lean`](lean/AlgebraicOptTensorRank/GinibreCircularLawMatrixMathlib.lean) + [`GinibreCircularLawMatrixStandalone.lean`](lean/AlgebraicOptTensorRank/GinibreCircularLawMatrixStandalone.lean) | 10 Mathlib4 / 12 Standalone | Complex Ginibre non-Hermitian ensemble & Schur departure from normality ($N=2$, 40k samples: $\mathbb{E}[\sum\lvert\lambda\rvert^2] = 1.504 \approx 3/2$, $\mathbb{E}[\Delta^2] = 0.506 \approx 1/2$, `0` Schur viols, Hermitian control `0.000e0`), $8\times 8$ Jordan nilpotent wall ($\varepsilon=10^{-8} \implies \rho=0.1$, `1.0e7x` sensitivity blowup), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GordonMinmaxGaussianMathlib.lean`](lean/AlgebraicOptTensorRank/GordonMinmaxGaussianMathlib.lean) + [`GordonMinmaxGaussianStandalone.lean`](lean/AlgebraicOptTensorRank/GordonMinmaxGaussianStandalone.lean) | 8 Mathlib4 / 11 Standalone | Gordon Gaussian min-max singular value theorem on tall $16\times 4$ matrices (exact $\sqrt{m}\pm\sqrt{n} = 4 \pm 2$ sandwich with bounded condition number), square $4\times 4$ Edelman heavy-tail condition-number explosion wall (`> 5000x` worst-case blowup), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HallMarriageBipartiteMathlib.lean`](lean/AlgebraicOptTensorRank/HallMarriageBipartiteMathlib.lean) + [`HallMarriageBipartiteStandalone.lean`](lean/AlgebraicOptTensorRank/HallMarriageBipartiteStandalone.lean) | 10 Mathlib4 / 11 Standalone | Hall's Marriage Theorem & Birkhoff–von Neumann decomposition ($3$-regular $8+8$: `0/255` Hall viols, perfect matching `8/8`, BvN `0.000e0`), Hall-deficient obstruction wall ($\lvert S\rvert=5, \lvert N(S)\rvert=3 \implies \delta=2$, exact König–Ore matching `6/8`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SchauderBrouwerFixedPtMathlib.lean`](lean/AlgebraicOptTensorRank/SchauderBrouwerFixedPtMathlib.lean) + [`SchauderBrouwerFixedPtStandalone.lean`](lean/AlgebraicOptTensorRank/SchauderBrouwerFixedPtStandalone.lean) | 12 Mathlib4 / 12 Standalone | Brouwer–Schauder fixed point & Sperner rainbow parity on $\Delta^2$ ($N=32$: `rainbow = 1`, fixed-point residual `9.62e-17`, `simp_err = 0.000e0`), non-convex punctured annulus wall ($\pi/3$ rotation yields uniform displacement `0.4000`, zero fixed points), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SauerShelahVcDimMathlib.lean`](lean/AlgebraicOptTensorRank/SauerShelahVcDimMathlib.lean) + [`SauerShelahVcDimStandalone.lean`](lean/AlgebraicOptTensorRank/SauerShelahVcDimStandalone.lean) | 12 Mathlib4 / 14 Standalone | Sauer–Shelah–Perles VC-dimension shatter lemma (sharp $\Phi(10,3)=176$, `0/210` 4-sets shattered, `177`-th set triggers `16`-subset shatter; intervals `56 = Phi(10,2)`), unbounded-VC exponential $2^n$ wall ($2^{20} = 1{,}048{,}576$ vs $\Phi(20,3)=1{,}351$, `776.15x` blowup), `10x10` + `8x8` + `6x6` SOS certs. |
| [`TuttePolyChromaticMathlib.lean`](lean/AlgebraicOptTensorRank/TuttePolyChromaticMathlib.lean) + [`TuttePolyChromaticStandalone.lean`](lean/AlgebraicOptTensorRank/TuttePolyChromaticStandalone.lean) | 13 Mathlib4 / 14 Standalone | Tutte–Chromatic deletion–contraction polynomials on $C_5$ & wheel $W_5$ (`c5_viols = 0, w5_viols = 0`, exact $P(C_5,4) = P(P_5,4) - P(C_4,4) = 324 - 84 = 240$, `dc_err = 0`), odd-cycle $P(C_5, 2) = 0$ & clique $P(K_4, 3) = 0$ obstruction walls (`P(K_4, 4) = 24`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PolyaBurnsideEnumMathlib.lean`](lean/AlgebraicOptTensorRank/PolyaBurnsideEnumMathlib.lean) + [`PolyaBurnsideEnumStandalone.lean`](lean/AlgebraicOptTensorRank/PolyaBurnsideEnumStandalone.lean) | 15 Mathlib4 / 17 Standalone | Pólya–Burnside cycle-index orbit enumeration ($C_6, C_8$ necklaces, $D_6$ bracelets, rotational cube group $S_4$ `cube_k2 = 10, cube_k3 = 57`, `0` brute-force orbit discrepancies), naive $k^n/\lvert G\rvert$ division counterexample (`64/24 = 2.6667`, `3.75x` undercount), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SchurColoringSumMathlib.lean`](lean/AlgebraicOptTensorRank/SchurColoringSumMathlib.lean) + [`SchurColoringSumStandalone.lean`](lean/AlgebraicOptTensorRank/SchurColoringSumStandalone.lean) | 12 Mathlib4 / 12 Standalone | Schur's theorem on monochromatic sum-free partitions (exhaustive $S(2) = 4$: `0` valid 2-colorings at $n=5$; symmetry-broken DFS $S(3) = 13$: `0` valid 3-colorings at $n=14$, `3/3` extensions blocked), sharp $S(2)=4$ and $S(3)=13$ sum-free partition witnesses, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KruskalMatroidGreedyMathlib.lean`](lean/AlgebraicOptTensorRank/KruskalMatroidGreedyMathlib.lean) + [`KruskalMatroidGreedyStandalone.lean`](lean/AlgebraicOptTensorRank/KruskalMatroidGreedyStandalone.lean) | 10 Mathlib4 / 10 Standalone | Rado–Edmonds matroid greedy theorem and Kruskal MST (`mst_kruskal = mst_brute = 16` across `100` spanning trees; `384/384` $K_4$ basis-exchange checks with `0` viols), non-matroid $P_4$ matching suboptimality boundary (`greedy = 6` vs `opt = 8`, ratio `4/3`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`MengerVertexConnectivityMathlib.lean`](lean/AlgebraicOptTensorRank/MengerVertexConnectivityMathlib.lean) + [`MengerVertexConnectivityStandalone.lean`](lean/AlgebraicOptTensorRank/MengerVertexConnectivityStandalone.lean) | 9 Mathlib4 / 9 Standalone | Menger's graph connectivity theorem (octahedron $K_{2,2,2}$ $\kappa = 4 = \text{min cut}$; Petersen graph `30/30` non-adjacent pairs $\kappa = 3$, `0` viols), bowtie Whitney separation boundary (`kappa = 1 < lambda = 2`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`TuttePerfectMatchingMathlib.lean`](lean/AlgebraicOptTensorRank/TuttePerfectMatchingMathlib.lean) + [`TuttePerfectMatchingStandalone.lean`](lean/AlgebraicOptTensorRank/TuttePerfectMatchingStandalone.lean) | 9 Mathlib4 / 9 Standalone | Tutte's 1-factor perfect matching theorem (prism $Y_3$ `0/64` violations, $\nu = 3$; Petersen graph `0/1024` violations, $\nu = 5$), bridged claw-of-triangles Berge–Tutte barrier (`deficiency = 2`, $\nu = 4 < 5$), `10x10` + `8x8` + `6x6` SOS certs. |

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
lean lean/AlgebraicOptTensorRank/TensorBorderRankStandalone.lean
lean lean/AlgebraicOptTensorRank/TropicalNewtonReluStandalone.lean
lean lean/AlgebraicOptTensorRank/IsoTns2DStandalone.lean
lean lean/AlgebraicOptTensorRank/RiemannianMatCompStandalone.lean
lean lean/AlgebraicOptTensorRank/MinPlusNetCalcStandalone.lean
lean lean/AlgebraicOptTensorRank/MeraScaleNetStandalone.lean
lean lean/AlgebraicOptTensorRank/SubmodularLovaszStandalone.lean
lean lean/AlgebraicOptTensorRank/StiefelGrassmannStandalone.lean
lean lean/AlgebraicOptTensorRank/OptimisticMirrorGameStandalone.lean
lean lean/AlgebraicOptTensorRank/PositroidPluckerClusterStandalone.lean
lean lean/AlgebraicOptTensorRank/BirkhoffPermanentVdwStandalone.lean
lean lean/AlgebraicOptTensorRank/KnapsackBellmanFptasStandalone.lean
lean lean/AlgebraicOptTensorRank/TutteChromaticPlanarStandalone.lean
lean lean/AlgebraicOptTensorRank/CatalanDyckMotzkinStandalone.lean
lean lean/AlgebraicOptTensorRank/RamseyTuranExtremalStandalone.lean
lean lean/AlgebraicOptTensorRank/MaxFlowMinCutDualityStandalone.lean
lean lean/AlgebraicOptTensorRank/HallKonigBipartiteStandalone.lean
lean lean/AlgebraicOptTensorRank/SpernerBrouwerFixedPointStandalone.lean
lean lean/AlgebraicOptTensorRank/CayleyHamiltonJordanStandalone.lean
lean lean/AlgebraicOptTensorRank/PerronCollatzWielandtStandalone.lean
lean lean/AlgebraicOptTensorRank/SchurComplementInertiaStandalone.lean
lean lean/AlgebraicOptTensorRank/CourantFischerInterlacingStandalone.lean
lean lean/AlgebraicOptTensorRank/SylvesterLyapunovStabilityStandalone.lean
lean lean/AlgebraicOptTensorRank/CholeskyLdlInertiaStandalone.lean
lean lean/AlgebraicOptTensorRank/BellmanOptimalControlLqrStandalone.lean
lean lean/AlgebraicOptTensorRank/SvdEckartYoungLowRankStandalone.lean
lean lean/AlgebraicOptTensorRank/KarushKuhnTuckerQpStandalone.lean
lean lean/AlgebraicOptTensorRank/LegendreFenchelMoreauEnvelopeStandalone.lean
lean lean/AlgebraicOptTensorRank/KreinMilmanExtremePointsStandalone.lean
lean lean/AlgebraicOptTensorRank/HadamardFischerDetBoundStandalone.lean
lean lean/AlgebraicOptTensorRank/MarchenkoPasturRandomMatrixStandalone.lean
lean lean/AlgebraicOptTensorRank/GershgorinBauerFikeSpecStandalone.lean
lean lean/AlgebraicOptTensorRank/SemicircleFreeConvolutionStandalone.lean
lean lean/AlgebraicOptTensorRank/LanczosKrylovTridiagStandalone.lean
lean lean/AlgebraicOptTensorRank/GinibreCircularLawMatrixStandalone.lean
lean lean/AlgebraicOptTensorRank/GordonMinmaxGaussianStandalone.lean
lean lean/AlgebraicOptTensorRank/HallMarriageBipartiteStandalone.lean
lean lean/AlgebraicOptTensorRank/SchauderBrouwerFixedPtStandalone.lean
lean lean/AlgebraicOptTensorRank/SauerShelahVcDimStandalone.lean
lean lean/AlgebraicOptTensorRank/TuttePolyChromaticStandalone.lean
lean lean/AlgebraicOptTensorRank/PolyaBurnsideEnumStandalone.lean
lean lean/AlgebraicOptTensorRank/SchurColoringSumStandalone.lean
lean lean/AlgebraicOptTensorRank/KruskalMatroidGreedyStandalone.lean
lean lean/AlgebraicOptTensorRank/MengerVertexConnectivityStandalone.lean
lean lean/AlgebraicOptTensorRank/TuttePerfectMatchingStandalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Detailed Specifications

Full derivations, boundary analyses, and numerical verification tables are documented in [`docs/`](docs/).
