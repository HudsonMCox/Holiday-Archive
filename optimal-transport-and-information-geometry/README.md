# Optimal Transport, Discrete Ricci Flow & Information Geometry — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers spanning globally strict 4th-order MTW(s) Radon-OT & 24-cell 5-designs, unbalanced Hellinger–Kantorovich (WFR) transport & zero-mul 8D $E_8$ 7-design barycenters, rotation-invariant $E_8$-Sliced Gromov–Wasserstein & Strassen Martingale OT, Birkhoff-certified Anderson Schrödinger bridges, Voronoi-cut Ollivier–Ricci curvature flow, and Amari dual-flat Bregman–Voronoi / Fisher–Rao geometry.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 94 Lean 4 modules.
- **Clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or constructive).
- **Zero external Rust crates** in all 47 numerical verifiers.

---

## Directory Structure

```text
optimal-transport-and-information-geometry/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated kernel, axiom, hygiene & Rust verifier
├── lean/
│   ├── OptimalTransportInfoGeom.lean
│   └── OptimalTransportInfoGeom/
│   │   ├── RadonOTMongeAmpereMathlib.lean
│   │   ├── RadonOTMongeAmpereStandalone.lean
│   │   ├── WfrE8BarycenterMathlib.lean
│   │   ├── WfrE8BarycenterStandalone.lean
│   │   ├── SgwMotRelationalMathlib.lean
│   │   ├── SgwMotRelationalStandalone.lean
│   │   ├── SchrodingerBirkhoffMathlib.lean
│   │   ├── SchrodingerBirkhoffStandalone.lean
│   │   ├── DiscreteRicciFlowMathlib.lean
│   │   ├── DiscreteRicciFlowStandalone.lean
│   │   ├── AmariInfoGeomMathlib.lean
│   │   ├── AmariInfoGeomStandalone.lean
│   │   ├── KalmanDareRiccatiMathlib.lean
│   │   ├── KalmanDareRiccatiStandalone.lean
│   │   ├── CausalDoCalculusIvMathlib.lean
│   │   ├── CausalDoCalculusIvStandalone.lean
│   │   ├── MeanFieldGameHjbMathlib.lean
│   │   ├── MeanFieldGameHjbStandalone.lean
│   │   ├── QuantumFisherHeisenbergMathlib.lean
│   │   ├── QuantumFisherHeisenbergStandalone.lean
│   │   ├── MarkovPerronPagerankMathlib.lean
│   │   ├── MarkovPerronPagerankStandalone.lean
│   │   ├── ConvexDualityWaterfillingMathlib.lean
│   │   ├── ConvexDualityWaterfillingStandalone.lean
│   │   ├── PinskerKlDpiMathlib.lean
│   │   ├── PinskerKlDpiStandalone.lean
│   │   ├── FenchelLegendreConjugateMathlib.lean
│   │   ├── FenchelLegendreConjugateStandalone.lean
│   │   ├── CramerRaoFisherMathlib.lean
│   │   ├── CramerRaoFisherStandalone.lean
│   │   ├── GaussMarkovBlueGlsMathlib.lean
│   │   ├── GaussMarkovBlueGlsStandalone.lean
│   │   ├── ShannonAwgnCapacityMathlib.lean
│   │   ├── ShannonAwgnCapacityStandalone.lean
│   │   ├── McmcDetailedBalanceMathlib.lean
│   │   ├── McmcDetailedBalanceStandalone.lean
│   │   ├── JensenBregmanDivergenceMathlib.lean
│   │   ├── JensenBregmanDivergenceStandalone.lean
│   │   ├── FokkerPlanckOrnsteinUhlenbeckMathlib.lean
│   │   ├── FokkerPlanckOrnsteinUhlenbeckStandalone.lean
│   │   ├── ChernoffHoeffdingTailMathlib.lean
│   │   ├── ChernoffHoeffdingTailStandalone.lean
│   │   ├── CramerChernoffLargeDeviationsMathlib.lean
│   │   ├── CramerChernoffLargeDeviationsStandalone.lean
│   │   ├── MartingaleDoobAzumaStopMathlib.lean
│   │   ├── MartingaleDoobAzumaStopStandalone.lean
│   │   ├── VonNeumannMinimaxGameMathlib.lean
│   │   ├── VonNeumannMinimaxGameStandalone.lean
│   │   ├── KullbackLeiblerSanovExponentMathlib.lean
│   │   ├── KullbackLeiblerSanovExponentStandalone.lean
│   │   ├── FisherRaoHellingerGeodesicMathlib.lean
│   │   ├── FisherRaoHellingerGeodesicStandalone.lean
│   │   ├── Wasserstein1KantorovichDualMathlib.lean
│   │   ├── Wasserstein1KantorovichDualStandalone.lean
│   │   ├── SinkhornEntropicRegularizedOtMathlib.lean
│   │   ├── SinkhornEntropicRegularizedOtStandalone.lean
│   │   ├── RenyisAlphaDivergenceMathlib.lean
│   │   ├── RenyisAlphaDivergenceStandalone.lean
│   │   ├── McdiarmidBoundedDiffsMathlib.lean
│   │   ├── McdiarmidBoundedDiffsStandalone.lean
│   │   ├── FannesAudenaertQuantumEntMathlib.lean
│   │   ├── FannesAudenaertQuantumEntStandalone.lean
│   │   ├── TalagrandConvexDistanceMathlib.lean
│   │   ├── TalagrandConvexDistanceStandalone.lean
│   │   ├── HolevoQuantumCapacityMathlib.lean
│   │   ├── HolevoQuantumCapacityStandalone.lean
│   │   ├── BorellTisGaussianConcMathlib.lean
│   │   ├── BorellTisGaussianConcStandalone.lean
│   │   ├── GirsanovCameronMartinMathlib.lean
│   │   ├── GirsanovCameronMartinStandalone.lean
│   │   ├── SchumacherQuantumCompressMathlib.lean
│   │   ├── SchumacherQuantumCompressStandalone.lean
│   │   ├── DudleyEntropyIntegralMathlib.lean
│   │   ├── DudleyEntropyIntegralStandalone.lean
│   │   ├── FeynmanKacPathSemigroupMathlib.lean
│   │   ├── FeynmanKacPathSemigroupStandalone.lean
│   │   ├── LevyKhintchineInfDivMathlib.lean
│   │   ├── LevyKhintchineInfDivStandalone.lean
│   │   ├── DoobMartingaleOptimalMathlib.lean
│   │   ├── DoobMartingaleOptimalStandalone.lean
│   │   ├── FordFulkersonMaxFlowMathlib.lean
│   │   ├── FordFulkersonMaxFlowStandalone.lean
│   │   ├── AzumaHoeffdingMartingaleMathlib.lean
│   │   ├── AzumaHoeffdingMartingaleStandalone.lean
│   │   ├── BorelCantelliTailMathlib.lean
│   │   ├── BorelCantelliTailStandalone.lean
│   │   ├── DeFinettiExchangeableMathlib.lean
│   │   ├── DeFinettiExchangeableStandalone.lean
│   │   ├── KolmogorovZeroOneMathlib.lean
│   │   ├── KolmogorovZeroOneStandalone.lean
│   │   ├── LawIteratedLogWalkMathlib.lean
│   │   ├── LawIteratedLogWalkStandalone.lean
│   │   ├── HewittSavageSymmetryMathlib.lean
│   │   ├── HewittSavageSymmetryStandalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`optimal_transport_info_geom_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── radon_ot_mtw_verifier.rs
│   │       ├── wfr_e8_barycenter_verifier.rs
│   │       ├── sgw_mot_verifier.rs
│   │       ├── schrodinger_birkhoff_verifier.rs
│   │       ├── discrete_ricci_flow_verifier.rs
│   │       ├── amari_info_geom_verifier.rs
│   │       ├── kalman_dare_riccati_verifier.rs
│   │       ├── causal_docalculus_iv_verifier.rs
│   │       ├── mean_field_game_hjb_verifier.rs
│   │       ├── quantum_fisher_heisenberg_verifier.rs
│   │       ├── markov_perron_pagerank_verifier.rs
│   │       ├── convex_duality_waterfilling_verifier.rs
│   │       ├── pinsker_kl_dpi_verifier.rs
│   │       ├── fenchel_legendre_conjugate_verifier.rs
│   │       ├── cramer_rao_fisher_verifier.rs
│   │       ├── gauss_markov_blue_gls_verifier.rs
│   │       ├── shannon_awgn_capacity_verifier.rs
│   │       ├── mcmc_detailed_balance_verifier.rs
│   │       ├── jensen_bregman_divergence_verifier.rs
│   │       ├── fokker_planck_ou_verifier.rs
│   │       ├── chernoff_hoeffding_tail_verifier.rs
│   │       ├── cramer_chernoff_large_deviations_verifier.rs
│   │       ├── martingale_doob_azuma_stop_verifier.rs
│   │       ├── von_neumann_minimax_game_verifier.rs
│   │       ├── kl_sanov_exponent_verifier.rs
│   │       ├── fisher_rao_hellinger_verifier.rs
│   │       ├── kantorovich_rubinstein_w1_verifier.rs
│   │       ├── sinkhorn_knopp_ot_verifier.rs
│   │       ├── renyi_alpha_divergence_verifier.rs
│   │       ├── mcdiarmid_bounded_diff_verifier.rs
│   │       ├── fannes_audenaert_entropy_verifier.rs
│   │       ├── talagrand_convex_dist_verifier.rs
│   │       ├── holevo_quantum_bound_verifier.rs
│   │       ├── borell_tis_gaussian_verifier.rs
│   │       ├── girsanov_cameron_martin_verifier.rs
│   │       ├── schumacher_quantum_compress_verifier.rs
│   │       ├── dudley_entropy_integral_verifier.rs
│   │       ├── feynman_kac_path_semigroup_verifier.rs
│   │       ├── levy_khintchine_infdiv_verifier.rs
│   │       ├── doob_martingale_stopping_verifier.rs
│   │       ├── ford_fulkerson_maxflow_verifier.rs
│   │       ├── azuma_hoeffding_martingale_verifier.rs
│   │       ├── borel_cantelli_tail_verifier.rs
│   │       ├── de_finetti_exchangeable_verifier.rs
│   │       ├── kolmogorov_zero_one_verifier.rs
│   │       ├── law_iterated_log_walk_verifier.rs
│   │       ├── hewitt_savage_symmetry_verifier.rs
│   └── results/
│   │       ├── radon_ot_mtw_audit.json
│   │       ├── wfr_e8_barycenter_audit.json
│   │       ├── sgw_mot_audit.json
│   │       ├── schrodinger_birkhoff_audit.json
│   │       ├── discrete_ricci_flow_audit.json
│   │       ├── amari_info_geom_audit.json
│   │       ├── kalman_dare_riccati_audit.json
│   │       ├── causal_docalculus_iv_audit.json
│   │       ├── mean_field_game_hjb_audit.json
│   │       ├── quantum_fisher_heisenberg_audit.json
│   │       ├── markov_perron_pagerank_audit.json
│   │       ├── convex_duality_waterfilling_audit.json
│   │       ├── pinsker_kl_dpi_audit.json
│   │       ├── fenchel_legendre_conjugate_audit.json
│   │       ├── cramer_rao_fisher_audit.json
│   │       ├── gauss_markov_blue_gls_audit.json
│   │       ├── shannon_awgn_capacity_audit.json
│   │       ├── mcmc_detailed_balance_audit.json
│   │       ├── jensen_bregman_divergence_audit.json
│   │       ├── fokker_planck_ou_audit.json
│   │       ├── chernoff_hoeffding_tail_audit.json
│   │       ├── cramer_chernoff_large_deviations_audit.json
│   │       ├── martingale_doob_azuma_stop_audit.json
│   │       ├── von_neumann_minimax_game_audit.json
│   │       ├── kl_sanov_exponent_audit.json
│   │       ├── fisher_rao_hellinger_audit.json
│   │       ├── kantorovich_rubinstein_w1_audit.json
│   │       ├── sinkhorn_knopp_ot_audit.json
│   │       ├── renyi_alpha_divergence_audit.json
│   │       ├── mcdiarmid_bounded_diff_audit.json
│   │       ├── fannes_audenaert_entropy_audit.json
│   │       ├── talagrand_convex_dist_audit.json
│   │       ├── holevo_quantum_bound_audit.json
│   │       ├── borell_tis_gaussian_audit.json
│   │       ├── girsanov_cameron_martin_audit.json
│   │       ├── schumacher_quantum_compress_audit.json
│   │       ├── dudley_entropy_integral_audit.json
│   │       ├── feynman_kac_path_semigroup_audit.json
│   │       ├── levy_khintchine_infdiv_audit.json
│   │       ├── doob_martingale_stopping_audit.json
│   │       ├── ford_fulkerson_maxflow_audit.json
│   │       ├── azuma_hoeffding_martingale_audit.json
│   │       ├── borel_cantelli_tail_audit.json
│   │       ├── de_finetti_exchangeable_audit.json
│   │       ├── kolmogorov_zero_one_audit.json
│   │       ├── law_iterated_log_walk_audit.json
│   │       ├── hewitt_savage_symmetry_audit.json
└── docs/
│   ├── RADON_SLICED_OT_QUANTIZER_SPEC.md
│   ├── WFR_E8_RADON_BARYCENTER_SPEC.md
│   ├── SGW_MOT_RELATIONAL_ALIGN_SPEC.md
│   ├── SCHRODINGER_BIRKHOFF_BRIDGE_SPEC.md
│   ├── DISCRETE_RICCI_FLOW_SPEC.md
│   ├── AMARI_INFO_GEOM_BREGMAN_SPEC.md
│   ├── KALMAN_DARE_RICCATI_SPEC.md
│   ├── CAUSAL_DOCALCULUS_IV_SPEC.md
│   ├── MEAN_FIELD_GAME_HJB_SPEC.md
│   ├── QUANTUM_FISHER_HEISENBERG_SPEC.md
│   ├── MARKOV_PERRON_PAGERANK_SPEC.md
│   ├── CONVEX_DUALITY_WATERFILLING_SPEC.md
│   ├── PINSKER_KL_DPI_SPEC.md
│   ├── FENCHEL_LEGENDRE_CONJUGATE_SPEC.md
│   ├── CRAMER_RAO_FISHER_SPEC.md
│   ├── GAUSS_MARKOV_BLUE_GLS_SPEC.md
│   ├── SHANNON_AWGN_CAPACITY_SPEC.md
│   ├── MCMC_DETAILED_BALANCE_SPEC.md
│   ├── JENSEN_BREGMAN_DIVERGENCE_SPEC.md
│   ├── FOKKER_PLANCK_OU_SPEC.md
│   ├── CHERNOFF_HOEFFDING_TAIL_SPEC.md
│   ├── CRAMER_CHERNOFF_LARGE_DEVIATIONS_SPEC.md
│   ├── MARTINGALE_DOOB_AZUMA_STOP_SPEC.md
│   ├── VON_NEUMANN_MINIMAX_GAME_SPEC.md
│   ├── KULLBACK_LEIBLER_SANOV_EXPONENT_SPEC.md
│   ├── FISHER_RAO_HELLINGER_GEODESIC_SPEC.md
│   ├── WASSERSTEIN1_KANTOROVICH_DUAL_SPEC.md
│   ├── SINKHORN_ENTROPIC_REGULARIZED_OT_SPEC.md
│   ├── RENYI_ALPHA_DIVERGENCE_SPEC.md
│   ├── MCDIARMID_BOUNDED_DIFFS_SPEC.md
│   ├── FANNES_AUDENAERT_QUANTUM_ENT_SPEC.md
│   ├── TALAGRAND_CONVEX_DISTANCE_SPEC.md
│   ├── HOLEVO_QUANTUM_CAPACITY_SPEC.md
│   ├── BORELL_TIS_GAUSSIAN_CONC_SPEC.md
│   ├── GIRSANOV_CAMERON_MARTIN_SPEC.md
│   ├── SCHUMACHER_QUANTUM_COMPRESS_SPEC.md
│   ├── DUDLEY_ENTROPY_INTEGRAL_SPEC.md
│   ├── FEYNMAN_KAC_PATH_SEMIGROUP_SPEC.md
│   ├── LEVY_KHINTCHINE_INFDIV_SPEC.md
│   ├── DOOB_MARTINGALE_OPTIMAL_SPEC.md
│   ├── FORD_FULKERSON_MAXFLOW_SPEC.md
│   ├── AZUMA_HOEFFDING_MARTINGALE_SPEC.md
│   ├── BOREL_CANTELLI_TAIL_SPEC.md
│   ├── DE_FINETTI_EXCHANGEABLE_SPEC.md
│   ├── KOLMOGOROV_ZERO_ONE_SPEC.md
│   ├── LAW_ITERATED_LOG_WALK_SPEC.md
│   ├── HEWITT_SAVAGE_SYMMETRY_SPEC.md
```

---

## Formal Lean 4 Modules (467 Mathlib4 + 608 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Scope & Numerical Verification |
| :--- | :--- | :--- |
| [`RadonOTMongeAmpereMathlib.lean`](lean/OptimalTransportInfoGeom/RadonOTMongeAmpereMathlib.lean) + [`RadonOTMongeAmpereStandalone.lean`](lean/OptimalTransportInfoGeom/RadonOTMongeAmpereStandalone.lean) | 19 Mathlib4 / 19 Standalone | Relativistic Pseudo-Huber strict 4th-order MTW(s) positivity (), dyadic 24-cell 5-design (`93.7x` SW variance collapse, `224.8x` faster than Sinkhorn), `+6.72 dB` zero-cal INT4 on KV outliers, `8x8` + `6x6` SOS certs. |
| [`WfrE8BarycenterMathlib.lean`](lean/OptimalTransportInfoGeom/WfrE8BarycenterMathlib.lean) + [`WfrE8BarycenterStandalone.lean`](lean/OptimalTransportInfoGeom/WfrE8BarycenterStandalone.lean) | 17 Mathlib4 / 19 Standalone | Zero-mul 8D $E_8$ spherical 7-design (`L=120`, exact 2/4/6-moments, `137.3x` variance collapse vs MC-120), cone-lifted unbalanced WFR disocclusion barycenter (`7.03x` lower L2 error, `0.000` ghost mass vs `0.523` for $W_2$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SgwMotRelationalMathlib.lean`](lean/OptimalTransportInfoGeom/SgwMotRelationalMathlib.lean) + [`SgwMotRelationalStandalone.lean`](lean/OptimalTransportInfoGeom/SgwMotRelationalStandalone.lean) | 18 Mathlib4 / 18 Standalone | Intrinsic $E_8$-Sliced Gromov–Wasserstein (`4.55e-14` exact cross-dim + $O(8)$ reflection invariance vs `5.40` naive SW, `123.7x` faster than full GW), Strassen-MOT unbiased quantizer (`6.70e-16` Pythagorean exactness, `27x-186.5x` lower 32-layer drift), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SchrodingerBirkhoffMathlib.lean`](lean/OptimalTransportInfoGeom/SchrodingerBirkhoffMathlib.lean) + [`SchrodingerBirkhoffStandalone.lean`](lean/OptimalTransportInfoGeom/SchrodingerBirkhoffStandalone.lean) | 17 Mathlib4 / 18 Standalone | Scale-invariant gauge-centered Anderson Schrödinger bridge (`1.82e9x` lower error at `eps=1e-3` where vanilla Sinkhorn NaNs on iter 1, `16.21x` fewer iters / `14.78x` faster at `eps=0.005`), Birkhoff Hilbert contraction & Bregman Pythagoras, `10x10` + `8x8` + `6x6` SOS certs. |
| [`DiscreteRicciFlowMathlib.lean`](lean/OptimalTransportInfoGeom/DiscreteRicciFlowMathlib.lean) + [`DiscreteRicciFlowStandalone.lean`](lean/OptimalTransportInfoGeom/DiscreteRicciFlowStandalone.lean) | 18 Mathlib4 / 19 Standalone | Voronoi-cut Ollivier–Ricci over-squashing surgery (`4.65x` Fiedler gap lift, `4.11x` vs degree-only, `1.43x` vs random; `0.000` curvature on flat tori), `16.69x` Ricci-flow separation, Forman–Ricci + Gauss–Bonnet link guard, `10x10` + `8x8` + `6x6` SOS certs. |
| [`AmariInfoGeomMathlib.lean`](lean/OptimalTransportInfoGeom/AmariInfoGeomMathlib.lean) + [`AmariInfoGeomStandalone.lean`](lean/OptimalTransportInfoGeom/AmariInfoGeomStandalone.lean) | 18 Mathlib4 / 19 Standalone | Amari dual-flat Bregman–Voronoi quantization (`52.69x` lower Left-IS spectral distortion, `2.76x` lower KL on peaked simplices, `1.0000x` flat control), Fisher–Rao natural gradient (`3.07e7x` lower KL loss, `0.000` reparam error), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KalmanDareRiccatiMathlib.lean`](lean/OptimalTransportInfoGeom/KalmanDareRiccatiMathlib.lean) + [`KalmanDareRiccatiStandalone.lean`](lean/OptimalTransportInfoGeom/KalmanDareRiccatiStandalone.lean) | 14 Mathlib4 / 20 Standalone | Discrete Algebraic Riccati (`DARE`) global contraction (`10,000x` spread -> `1.210e-16` parity, `dare_res = 2.776e-17`, `0` Loewner monotonicity violations), Joseph stabilized covariance staying strictly PSD (`+6.706e-14`) at `R=1e-13` where naive `(I-KC)P` collapses (`-3.828e-11`), unobservable divergence wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`CausalDoCalculusIvMathlib.lean`](lean/OptimalTransportInfoGeom/CausalDoCalculusIvMathlib.lean) + [`CausalDoCalculusIvStandalone.lean`](lean/OptimalTransportInfoGeom/CausalDoCalculusIvStandalone.lean) | 12 Mathlib4 / 20 Standalone | Causal Do-Calculus: Simpson confounder reversal (`-0.30` naive wrong sign vs `+0.10` Pearl backdoor ATE, `err = 2.776e-17`), Balke–Pearl sharp IV polytope `[+0.15, +0.45]` (`3.33x` tighter than Manski width `1.0`, strictly certifying `ACE > 0`), weak-instrument collapse wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`MeanFieldGameHjbMathlib.lean`](lean/OptimalTransportInfoGeom/MeanFieldGameHjbMathlib.lean) + [`MeanFieldGameHjbStandalone.lean`](lean/OptimalTransportInfoGeom/MeanFieldGameHjbStandalone.lean) | 12 Mathlib4 / 19 Standalone | Mean-Field Games (`MFG`) Lasry–Lions monotonicity uniqueness (`uniq_diff = 0.000e0`, `fp_res = 4.441e-16` from opposite extremes), congestion Price of Anarchy externality gap (`+0.013378`), anti-monotone pitchfork bifurcation wall (`gap = 0.985624`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`QuantumFisherHeisenbergMathlib.lean`](lean/OptimalTransportInfoGeom/QuantumFisherHeisenbergMathlib.lean) + [`QuantumFisherHeisenbergStandalone.lean`](lean/OptimalTransportInfoGeom/QuantumFisherHeisenbergStandalone.lean) | 11 Mathlib4 / 17 Standalone | Quantum Fisher Information (`QFI`) & Heisenberg $1/N$ metrology: GHZ $N=16$ saturating $F_Q = N^2 = 256$ (`16x` SQL gain), exact Pancharatnam–Berry Bloch octant geometric phase $\gamma = \pi/4$ (`0.00e0` err), dephasing wall collapsing GHZ below SQL (`8.19x` loss at $\eta=0.85$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`MarkovPerronPagerankMathlib.lean`](lean/OptimalTransportInfoGeom/MarkovPerronPagerankMathlib.lean) + [`MarkovPerronPagerankStandalone.lean`](lean/OptimalTransportInfoGeom/MarkovPerronPagerankStandalone.lean) | 12 Mathlib4 / 15 Standalone | Perron–Frobenius Markov mixing & Google PageRank (`alpha = 0.85`, Dobrushin $\tau_1 = 0.8500$, `0/120` contraction violations, `0.00e0` TV & stationary residual), lazy Ehrenfest reversible detailed balance (`0.00e0` exact), periodic 2-cycle wall (`TV = 1.0000` after 1,000 steps), `10x10` + `8x8` + `6x6` SOS certs. |
| [`ConvexDualityWaterfillingMathlib.lean`](lean/OptimalTransportInfoGeom/ConvexDualityWaterfillingMathlib.lean) + [`ConvexDualityWaterfillingStandalone.lean`](lean/OptimalTransportInfoGeom/ConvexDualityWaterfillingStandalone.lean) | 10 Mathlib4 / 14 Standalone | Convex KKT strong duality & Shannon water-filling (`gap = 4.44e-16`, `max KKT res = 8.88e-16`, `+0.4090` nats over uniform, `0/100` weak-duality viol), non-convex binary $\lbrace 0, 1 \rbrace$ wall (`p* = 0.25 > d* = 0.0`, strict gap `0.25`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PinskerKlDpiMathlib.lean`](lean/OptimalTransportInfoGeom/PinskerKlDpiMathlib.lean) + [`PinskerKlDpiStandalone.lean`](lean/OptimalTransportInfoGeom/PinskerKlDpiStandalone.lean) | 7 Mathlib4 / 10 Standalone | Gibbs–Shannon relative entropy & Pinsker inequality (`0/200` Gibbs/Pinsker viol on $\Delta_7$, Bernoulli asymptotic ratio `1.000000667`), Data-Processing Inequality (`0/100` Markov viol, BSC(0.2) Strong DPI `0.3365 <= 0.36`), support-violation ($D_{\mathrm{KL}} = +\infty, \mathrm{TV} = 0.25$) & `1.68x` asymmetry walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`FenchelLegendreConjugateMathlib.lean`](lean/OptimalTransportInfoGeom/FenchelLegendreConjugateMathlib.lean) + [`FenchelLegendreConjugateStandalone.lean`](lean/OptimalTransportInfoGeom/FenchelLegendreConjugateStandalone.lean) | 13 Mathlib4 / 15 Standalone | Legendre–Fenchel convex conjugate & Fenchel–Young inequality (`0/600` viol across $x^2/2, x^4/4, e^x$; Fenchel–Moreau $f^{*\ast} = f$ to `1.80e-5`), non-convex double-well $(x^2 - 1)^2$ wall (`f(0) = 1.0` vs convex hull `f**(0) = 0.0`, hull err `3.55e-15`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`CramerRaoFisherMathlib.lean`](lean/OptimalTransportInfoGeom/CramerRaoFisherMathlib.lean) + [`CramerRaoFisherStandalone.lean`](lean/OptimalTransportInfoGeom/CramerRaoFisherStandalone.lean) | 6 Mathlib4 / 12 Standalone | Cramér–Rao Lower Bound & Fisher information (Gaussian $n=25, \sigma^2=4$: `CRLB = 0.16`, `MVUE_err = 0.000e0`, `0/50` unbiased viol; Bernoulli 20k MC `1.2451x` vs `1.25x`), biased shrinkage `0.5 * X_bar` wall (`Var = 0.04 < 0.16`, yet `MSE = 2.29 = 14.31x` worse at $\mu = 3$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaussMarkovBlueGlsMathlib.lean`](lean/OptimalTransportInfoGeom/GaussMarkovBlueGlsMathlib.lean) + [`GaussMarkovBlueGlsStandalone.lean`](lean/OptimalTransportInfoGeom/GaussMarkovBlueGlsStandalone.lean) | 7 Mathlib4 / 11 Standalone | Gauss–Markov BLUE optimality (`0/100` PSD violations of $\mathrm{Cov}(C) - \mathrm{Cov}(\mathrm{OLS}) = D D^\top$, `max_id_err = 1.55e-15`), Aitken GLS `48.80x` sharper than OLS under `200x` heteroscedasticity, collinear design singularity wall (`|det(X^T X)| = 9.10e-13`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`ShannonAwgnCapacityMathlib.lean`](lean/OptimalTransportInfoGeom/ShannonAwgnCapacityMathlib.lean) + [`ShannonAwgnCapacityStandalone.lean`](lean/OptimalTransportInfoGeom/ShannonAwgnCapacityStandalone.lean) | 8 Mathlib4 / 11 Standalone | Shannon AWGN capacity ($C(3)=1, C(15)=2, C(63)=3$; ultimate $E_b/N_0 = \ln 2 = -1.5917\text{ dB}$, lim err `2.35e-8`) & Gaussian max-entropy (`0/20` viol, `+0.2546` bits over Uniform, `+0.1044` over Laplace), Fano converse wall ($R = 2 > C = 1 \implies P_e \ge 0.500000$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`McmcDetailedBalanceMathlib.lean`](lean/OptimalTransportInfoGeom/McmcDetailedBalanceMathlib.lean) + [`McmcDetailedBalanceStandalone.lean`](lean/OptimalTransportInfoGeom/McmcDetailedBalanceStandalone.lean) | 5 Mathlib4 / 9 Standalone | Metropolis–Hastings detailed balance (`max_db_err = 0.000e0`, `stat_err = 7.18e-16`), spectral-gap $\chi^2$ contraction (`well_gap = 0.192785`, `max_chi2_ratio = 0.4613 <= 1`, `tv_30 = 0.001458`), metastable double-well (`>66,000x` gap collapse to `2.89e-6`, `99.97%` trapped) & broken Kolmogorov cycle (`0.2865`) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`JensenBregmanDivergenceMathlib.lean`](lean/OptimalTransportInfoGeom/JensenBregmanDivergenceMathlib.lean) + [`JensenBregmanDivergenceStandalone.lean`](lean/OptimalTransportInfoGeom/JensenBregmanDivergenceStandalone.lean) | 5 Mathlib4 / 9 Standalone | Exact Jensen–Bregman gap identity (KL `0.596748`, err `1.11e-16`; Itakura–Saito `0.284201`, err `0.000e0`), Banerjee universal centroid optimality (`1.11e-16`) & generalized 3-point identity (`1.11e-16`), concave $\sqrt{x}$ inversion (`-0.1001`) & KL asymmetry/triangle-violation (`+0.3107`) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`FokkerPlanckOrnsteinUhlenbeckMathlib.lean`](lean/OptimalTransportInfoGeom/FokkerPlanckOrnsteinUhlenbeckMathlib.lean) + [`FokkerPlanckOrnsteinUhlenbeckStandalone.lean`](lean/OptimalTransportInfoGeom/FokkerPlanckOrnsteinUhlenbeckStandalone.lean) | 4 Mathlib4 / 11 Standalone | Exact Ornstein–Uhlenbeck Fokker–Planck stationary Gaussian equilibrium ($\sigma_{\infty}^2 = D/\theta$, exact fluctuation–dissipation balance & exponential KL-entropy decay $e^{-2\theta t}$), negative-drift anti-restoring blowup wall ($\theta < 0$ unbounded variance explosion), `10x10` + `8x8` + `6x6` SOS certs. |
| [`ChernoffHoeffdingTailMathlib.lean`](lean/OptimalTransportInfoGeom/ChernoffHoeffdingTailMathlib.lean) + [`ChernoffHoeffdingTailStandalone.lean`](lean/OptimalTransportInfoGeom/ChernoffHoeffdingTailStandalone.lean) | 6 Mathlib4 / 12 Standalone | Hoeffding & multiplicative Chernoff sub-Gaussian exponential tail concentration bounds vs exact binomial tails across deviations, Markov/Chebyshev polynomial-tail looseness & heavy-tailed boundary counterexample, `10x10` + `8x8` + `6x6` SOS certs. |
| [`CramerChernoffLargeDeviationsMathlib.lean`](lean/OptimalTransportInfoGeom/CramerChernoffLargeDeviationsMathlib.lean) + [`CramerChernoffLargeDeviationsStandalone.lean`](lean/OptimalTransportInfoGeom/CramerChernoffLargeDeviationsStandalone.lean) | 5 Mathlib4 / 7 Standalone | Cramér large deviations rate function $I(0.7) = 0.082283$ (Legendre duality err `5.551e-17`, Pinsker margin `0.002283`) & monotone exact binomial convergence ($n = 50, 100, 400$), heavy-tailed Cauchy breakdown wall ($\mathbb{P}(\bar{X}_{400} \ge 1) = 1/4$, `6.522e14x` heavier than Bernoulli), `10x10` + `8x8` + `6x6` SOS certs. |
| [`MartingaleDoobAzumaStopMathlib.lean`](lean/OptimalTransportInfoGeom/MartingaleDoobAzumaStopMathlib.lean) + [`MartingaleDoobAzumaStopStandalone.lean`](lean/OptimalTransportInfoGeom/MartingaleDoobAzumaStopStandalone.lean) | 8 Mathlib4 / 10 Standalone | Discrete martingales, Gambler's Ruin Doob optional stopping (`p_err = 5.55e-16`, `t_err = 2.13e-14`, `ost_err = 5.33e-15`) & Azuma–Hoeffding tail (`4.914x` safety margin), unbounded hitting-time $\tau_1$ wall ($\mathbb{E}[S_{\tau_1}] - S_0 = +1.0$ as $\mathbb{E}[\tau_1] = +\infty$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`VonNeumannMinimaxGameMathlib.lean`](lean/OptimalTransportInfoGeom/VonNeumannMinimaxGameMathlib.lean) + [`VonNeumannMinimaxGameStandalone.lean`](lean/OptimalTransportInfoGeom/VonNeumannMinimaxGameStandalone.lean) | 12 Mathlib4 / 15 Standalone | von Neumann zero-sum minimax theorem, exact mixed Nash saddle equilibrium ($v^\ast = 1$, indifference error $< 10^{-15}$, bilinear saddle decomposition) & pure-strategy duality gap wall ($\max\min = -1 < +3 = \min\max$, pure gap $= 4$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KullbackLeiblerSanovExponentMathlib.lean`](lean/OptimalTransportInfoGeom/KullbackLeiblerSanovExponentMathlib.lean) + [`KullbackLeiblerSanovExponentStandalone.lean`](lean/OptimalTransportInfoGeom/KullbackLeiblerSanovExponentStandalone.lean) | 9 Mathlib4 / 11 Standalone | Sanov large deviations & Csiszár I-projection Pythagorean equality (`boundary_pyth_err = 3.33e-16`, `0` violations over 5,151 simplex points, exact $n=80$ multinomial convergence), reverse-KL asymmetry (`gap = 0.0113`) & Gaussian CLT far-tail underestimation wall ($169/122$ vs $\ln 5$, `13.93%` error), `10x10` + `8x8` + `6x6` SOS certs. |
| [`FisherRaoHellingerGeodesicMathlib.lean`](lean/OptimalTransportInfoGeom/FisherRaoHellingerGeodesicMathlib.lean) + [`FisherRaoHellingerGeodesicStandalone.lean`](lean/OptimalTransportInfoGeom/FisherRaoHellingerGeodesicStandalone.lean) | 6 Mathlib4 / 11 Standalone | Fisher–Rao Riemannian geodesic & sphere–Hellinger isometry ($\mathrm{BC}=24/25$, $H=1/5=\sqrt{2}\sin(d_{\mathrm{FR}}/4)$ err `5.55e-17`, geodesic arc err `1.42e-10`), $\Delta_3$ linear-mixture excess length (`+0.0636`) & Euclidean metric distortion (`gap = 1.155`) wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`Wasserstein1KantorovichDualMathlib.lean`](lean/OptimalTransportInfoGeom/Wasserstein1KantorovichDualMathlib.lean) + [`Wasserstein1KantorovichDualStandalone.lean`](lean/OptimalTransportInfoGeom/Wasserstein1KantorovichDualStandalone.lean) | 7 Mathlib4 / 15 Standalone | 1D Wasserstein-1 Kantorovich–Rubinstein primal–dual–CDF exact triple equality ($W_1 = 3/2$, gap `2.22e-16`, `0/81` Lip viols), non-1-Lipschitz (`Lip=3`, excess `3.0`) & Total-Variation blindness ($\mathrm{TV}=1$ vs $W_1=100$) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SinkhornEntropicRegularizedOtMathlib.lean`](lean/OptimalTransportInfoGeom/SinkhornEntropicRegularizedOtMathlib.lean) + [`SinkhornEntropicRegularizedOtStandalone.lean`](lean/OptimalTransportInfoGeom/SinkhornEntropicRegularizedOtStandalone.lean) | 4 Mathlib4 / 17 Standalone | Sinkhorn–Knopp entropic OT convergence to exact $W_1 = 1.0$ (`gap = 2.22e-16`, `marg_err = 5.55e-17` at $\varepsilon = 0.05$, vs independent product `1.42`), large-$\varepsilon$ entropic blur (`+0.3952` excess at $\varepsilon = 20$) & unstabilized exp-domain IEEE-754 underflow (`marg_err = 0.30` / instant `NaN` at $\varepsilon = 10^{-4}$) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`RenyisAlphaDivergenceMathlib.lean`](lean/OptimalTransportInfoGeom/RenyisAlphaDivergenceMathlib.lean) + [`RenyisAlphaDivergenceStandalone.lean`](lean/OptimalTransportInfoGeom/RenyisAlphaDivergenceStandalone.lean) | 9 Mathlib4 / 17 Standalone | Rényi $\alpha$-divergence strict monotone ladder ($0.25 \to 0.5 \to 1 \to 2 \to 4 \to \infty$), exact Bhattacharyya (`err = 0.000e0`), $\chi^2$ (`1 + chi^2 = 1.42`, err `1.67e-16`), KL limit (`1.52e-8`) & $D_\infty = \ln 2$, $D_2$ asymmetry (`gap = 0.3107`) & $\alpha=\infty$ tail-blowup (`D_inf = ln 500 = 6.215`, `126.83x` over $D_{0.5}$) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`McdiarmidBoundedDiffsMathlib.lean`](lean/OptimalTransportInfoGeom/McdiarmidBoundedDiffsMathlib.lean) + [`McdiarmidBoundedDiffsStandalone.lean`](lean/OptimalTransportInfoGeom/McdiarmidBoundedDiffsStandalone.lean) | 11 Mathlib4 / 12 Standalone | McDiarmid bounded-differences concentration (`0/6` tail viols, `3.60x` margin at $t=1/3$) & Efron–Stein variance exact saturation on $\lbrace 0,1 \rbrace^{12}$ (`Var = 1/48` err `1.04e-15`), high-sensitivity XOR parity wall (`144x` sensitivity blowup, `12x` variance inflation, vacuous McDiarmid `0.959`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`FannesAudenaertQuantumEntMathlib.lean`](lean/OptimalTransportInfoGeom/FannesAudenaertQuantumEntMathlib.lean) + [`FannesAudenaertQuantumEntStandalone.lean`](lean/OptimalTransportInfoGeom/FannesAudenaertQuantumEntStandalone.lean) | 9 Mathlib4 / 12 Standalone | Fannes–Audenaert sharp von Neumann entropy continuity (exact isotropic saturation at $d=4, T=0.25$, `err = 1.11e-16`; `0/5` viols), high-dimension $O(\ln d)$ non-Lipschitz wall at fixed $T=0.05$ ($d=2 \to 10^9$ inflates jump `6.22x` to `1.235`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`TalagrandConvexDistanceMathlib.lean`](lean/OptimalTransportInfoGeom/TalagrandConvexDistanceMathlib.lean) + [`TalagrandConvexDistanceStandalone.lean`](lean/OptimalTransportInfoGeom/TalagrandConvexDistanceStandalone.lean) | 9 Mathlib4 / 13 Standalone | Talagrand convex distance inequality on $\lbrace 0, 1 \rbrace^{10}$ ($A=\lbrace k\le 3\rbrace$, $\mathbb{P}(A)=11/64$, exact $\mathbb{E}[e^{d_T^2/4}]\mathbb{P}(A)=0.2273 \le 1$, max $d_T = 7/\sqrt{10}$ err `0.000e0`), non-convex XOR parity cap wall ($\mathbb{P}(B)=0.5$, $d_T$ capped at `1.0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HolevoQuantumCapacityMathlib.lean`](lean/OptimalTransportInfoGeom/HolevoQuantumCapacityMathlib.lean) + [`HolevoQuantumCapacityStandalone.lean`](lean/OptimalTransportInfoGeom/HolevoQuantumCapacityStandalone.lean) | 9 Mathlib4 / 14 Standalone | Holevo quantum accessible-information bound (orthogonal qubit $\chi = \ln 2$ err `0.000e0`; non-orthogonal overlap $1/2$ hierarchy $I_{\mathrm{Helstrom}} = 0.4474 < \chi = H_2(3/4) = 0.5623 < \ln 2$), super-Holevo 4-state-in-1-qubit wall (`50.0%` irreversible information loss), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BorellTisGaussianConcMathlib.lean`](lean/OptimalTransportInfoGeom/BorellTisGaussianConcMathlib.lean) + [`BorellTisGaussianConcStandalone.lean`](lean/OptimalTransportInfoGeom/BorellTisGaussianConcStandalone.lean) | 7 Mathlib4 / 11 Standalone | Borell–TIS Gaussian isoperimetric concentration on 1-Lipschitz Rayleigh norm $\lVert g \rVert_2$ ($\mu = \sqrt{\pi/2}$ err `5.55e-15`, $\mathrm{Var} = 2 - \pi/2 \le 1$ err `1.57e-13`, `0/5` viols, `94.19x` safety margin at $t=3$), non-Lipschitz quadratic $R^2$ tail wall (`5.32e11x` sub-Gaussian violation at $t=8$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GirsanovCameronMartinMathlib.lean`](lean/OptimalTransportInfoGeom/GirsanovCameronMartinMathlib.lean) + [`GirsanovCameronMartinStandalone.lean`](lean/OptimalTransportInfoGeom/GirsanovCameronMartinStandalone.lean) | 9 Mathlib4 / 11 Standalone | Girsanov–Cameron–Martin Brownian measure change ($\mathbb{E}_P[Z_T]=1$ err `2.44e-15`, mean shift err `8.44e-15`, variance invariance err `4.00e-15`, $D_{\mathrm{KL}}(Q\Vert P) = \frac{1}{2}\theta^2 T$ err `1.02e-14`), uncompensated Itô drift wall (`naive_mass = 20.09` at $\theta=2, T=1.5$; `90.02x` blowup at $\theta=3, T=1$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SchumacherQuantumCompressMathlib.lean`](lean/OptimalTransportInfoGeom/SchumacherQuantumCompressMathlib.lean) + [`SchumacherQuantumCompressStandalone.lean`](lean/OptimalTransportInfoGeom/SchumacherQuantumCompressStandalone.lean) | 5 Mathlib4 / 8 Standalone | Schumacher quantum source coding on $\rho^{\otimes n}$ ($S(\rho) = H_2(0.85) = 0.60984$ bits, `tr_err = 8.88e-16`; at $R=0.80 > S(\rho)$, `64x` dim reduction with `F30 = 0.9825, F60 = 0.9946`), sub-entropy converse wall ($R=0.35 < S(\rho)$ collapses optimal fidelity to `0.0581` at $n=60$, `17.1x` loss), `10x10` + `8x8` + `6x6` SOS certs. |
| [`DudleyEntropyIntegralMathlib.lean`](lean/OptimalTransportInfoGeom/DudleyEntropyIntegralMathlib.lean) + [`DudleyEntropyIntegralStandalone.lean`](lean/OptimalTransportInfoGeom/DudleyEntropyIntegralStandalone.lean) | 5 Mathlib4 / 6 Standalone | Dudley chaining entropy integral & finite Gaussian max bound ($\mathbb{E}[\max(g_1,g_2)]=1/\sqrt{\pi}$ err `6.01e-13`, `0/6` viols across $M=2..256$, exact $B_2^d$ integral $I(1)=1.415735$ err `2.51e-13`), non-Donsker critical $\ln N = \varepsilon^{-2}$ wall (`2.303 -> 13.816`, `6.000x` log divergence), `10x10` + `8x8` + `6x6` SOS certs. |
| [`FeynmanKacPathSemigroupMathlib.lean`](lean/OptimalTransportInfoGeom/FeynmanKacPathSemigroupMathlib.lean) + [`FeynmanKacPathSemigroupStandalone.lean`](lean/OptimalTransportInfoGeom/FeynmanKacPathSemigroupStandalone.lean) | 13 Mathlib4 / 10 Standalone | Feynman–Kac harmonic path-integral semigroup & Mehler kernel (`semi_err = 8.33e-17`, Hermite decay `1.67e-16`, exact trace `0.000e0`, $E_0 = 1/2$ err `3.16e-15`), unbounded-below $V(x) = -x^4$ wall (`E(L=2..4) = -8.125 -> -168.125`, `20.69x` collapse), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LevyKhintchineInfDivMathlib.lean`](lean/OptimalTransportInfoGeom/LevyKhintchineInfDivMathlib.lean) + [`LevyKhintchineInfDivStandalone.lean`](lean/OptimalTransportInfoGeom/LevyKhintchineInfDivStandalone.lean) | 11 Mathlib4 / 12 Standalone | Lévy–Khintchine representation & infinite divisibility (Gaussian/Poisson/Cauchy `max_id_err = 3.14e-16`, Gamma($k=2$) LK integral err `1.76e-14`), bounded-support Rademacher wall ($\cos \pi = -1 < 0$, real square gap `1.0000`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`DoobMartingaleOptimalMathlib.lean`](lean/OptimalTransportInfoGeom/DoobMartingaleOptimalMathlib.lean) + [`DoobMartingaleOptimalStandalone.lean`](lean/OptimalTransportInfoGeom/DoobMartingaleOptimalStandalone.lean) | 8 Mathlib4 / 9 Standalone | Doob Optional Stopping & $L^2$ maximal martingale inequalities ($[-4,+6]$ barrier: `ost_err = 4.89e-15`, $E[\tau] = 24$ err `2.13e-14`, exhaustive $2^{12}$ check `l2_ratio = 1.5176 <= 4`), unbounded one-sided stopping $\tau_1$ wall (`wall_viol = 1.0`, $O(\sqrt{K})$ blowup `15.92 -> 159.57`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`FordFulkersonMaxFlowMathlib.lean`](lean/OptimalTransportInfoGeom/FordFulkersonMaxFlowMathlib.lean) + [`FordFulkersonMaxFlowStandalone.lean`](lean/OptimalTransportInfoGeom/FordFulkersonMaxFlowStandalone.lean) | 10 Mathlib4 / 10 Standalone | Ford–Fulkerson / Edmonds–Karp Max-Flow Min-Cut strong duality (CLRS 6-node network `max_flow = min_cut = 23`, `0` conservation & capacity viols), no-backward-edge greedy diamond wall (`wall_greedy = 1` vs `diamond_opt = 2`, strictly stuck without residual reversal), `10x10` + `8x8` + `6x6` SOS certs. |
| [`AzumaHoeffdingMartingaleMathlib.lean`](lean/OptimalTransportInfoGeom/AzumaHoeffdingMartingaleMathlib.lean) + [`AzumaHoeffdingMartingaleStandalone.lean`](lean/OptimalTransportInfoGeom/AzumaHoeffdingMartingaleStandalone.lean) | 9 Mathlib4 / 10 Standalone | Azuma–Hoeffding martingale bounded-difference concentration (exhaustive $2^{12}$ paths, $\sum c_k^2 = 34.1$: `0` tail viols, `max_ratio = 0.3176`, MGF `44.14 <= 70.99`), zero-mean heavy-jump wall (`+26` w.p. `1/27`: `wall_tail = 0.3642` exceeds naive `8.48e-5` by `4,293.98x`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BorelCantelliTailMathlib.lean`](lean/OptimalTransportInfoGeom/BorelCantelliTailMathlib.lean) + [`BorelCantelliTailStandalone.lean`](lean/OptimalTransportInfoGeom/BorelCantelliTailStandalone.lean) | 12 Mathlib4 / 10 Standalone | First and Second Borel–Cantelli lemmas (convergent Basel $p_n = 1/n^2$ tail `basel_err = 1.51e-14`, `0` union-bound viols; independent harmonic survival $\prod_{k=2}^N (1-1/k) = 1/N$ err `1.39e-17`), dependent nested-interval $A_n = [0, 1/n)$ boundary counterexample (`H_10000 = 8.79`, `gap = 0.9990`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`DeFinettiExchangeableMathlib.lean`](lean/OptimalTransportInfoGeom/DeFinettiExchangeableMathlib.lean) + [`DeFinettiExchangeableStandalone.lean`](lean/OptimalTransportInfoGeom/DeFinettiExchangeableStandalone.lean) | 11 Mathlib4 / 11 Standalone | de Finetti exchangeable representation theorem ($\mathrm{Beta}(2,3)$ mixture over all $2^6 = 64$ tuples: `sym_err = 0.000e0`, $\operatorname{Cov}(X_1,X_2) = 1/25$, `cov_err = 1.04e-16`, integral `mix_err = 1.21e-17`), finite non-extendable hypergeometric urn boundary ($\operatorname{Cov} = -1/12 < 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KolmogorovZeroOneMathlib.lean`](lean/OptimalTransportInfoGeom/KolmogorovZeroOneMathlib.lean) + [`KolmogorovZeroOneStandalone.lean`](lean/OptimalTransportInfoGeom/KolmogorovZeroOneStandalone.lean) | 10 Mathlib4 / 11 Standalone | Kolmogorov's 0–1 law (independent Bernoulli prefix–suffix factorization across $2^{10} = 1024$ paths: `indep_err = 0.000e0`), dependent reinforced Pólya urn tail counterexample ($P(\Theta \le 1/2) = 11/16 = 0.6875$, `polya_err = 2.22e-16`, `non_01_gap = 0.3125`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LawIteratedLogWalkMathlib.lean`](lean/OptimalTransportInfoGeom/LawIteratedLogWalkMathlib.lean) + [`LawIteratedLogWalkStandalone.lean`](lean/OptimalTransportInfoGeom/LawIteratedLogWalkStandalone.lean) | 10 Mathlib4 / 9 Standalone | Law of the Iterated Logarithm (exact $n=20$ sub-Gaussian MGF `mgf_err = 2.84e-13`, `0` Chernoff viols; 200k-step Rademacher LIL ratio `0.6781`), heavy-tailed Cauchy walk boundary (`cauchy_med_ratio = 143.05`, `cauchy_max_ratio = 118613.45`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HewittSavageSymmetryMathlib.lean`](lean/OptimalTransportInfoGeom/HewittSavageSymmetryMathlib.lean) + [`HewittSavageSymmetryStandalone.lean`](lean/OptimalTransportInfoGeom/HewittSavageSymmetryStandalone.lean) | 10 Mathlib4 / 9 Standalone | Hewitt–Savage 0–1 law and symmetric walk recurrence (`u10_err = 0.000e0`, Stirling `rel = 1.25e-4`, exhaustive $2^{12}$ paths `no_ret12 = 924`, `p_ret1000 = 0.982161`), non-permutation-invariant coordinate event boundary (`P(E) = 0.5000`, `sym_defect = 0.2500`), `10x10` + `8x8` + `6x6` SOS certs. |

---

## Reproducing All Checks

```bash
cd optimal-transport-and-information-geometry
./verify.sh
```

Or individually:
- **Standalone Zero-Mathlib Lean 4 modules (Lean 4.36+):**
```bash
lean lean/OptimalTransportInfoGeom/RadonOTMongeAmpereStandalone.lean
lean lean/OptimalTransportInfoGeom/WfrE8BarycenterStandalone.lean
lean lean/OptimalTransportInfoGeom/SgwMotRelationalStandalone.lean
lean lean/OptimalTransportInfoGeom/SchrodingerBirkhoffStandalone.lean
lean lean/OptimalTransportInfoGeom/DiscreteRicciFlowStandalone.lean
lean lean/OptimalTransportInfoGeom/AmariInfoGeomStandalone.lean
lean lean/OptimalTransportInfoGeom/KalmanDareRiccatiStandalone.lean
lean lean/OptimalTransportInfoGeom/CausalDoCalculusIvStandalone.lean
lean lean/OptimalTransportInfoGeom/MeanFieldGameHjbStandalone.lean
lean lean/OptimalTransportInfoGeom/QuantumFisherHeisenbergStandalone.lean
lean lean/OptimalTransportInfoGeom/MarkovPerronPagerankStandalone.lean
lean lean/OptimalTransportInfoGeom/ConvexDualityWaterfillingStandalone.lean
lean lean/OptimalTransportInfoGeom/PinskerKlDpiStandalone.lean
lean lean/OptimalTransportInfoGeom/FenchelLegendreConjugateStandalone.lean
lean lean/OptimalTransportInfoGeom/CramerRaoFisherStandalone.lean
lean lean/OptimalTransportInfoGeom/GaussMarkovBlueGlsStandalone.lean
lean lean/OptimalTransportInfoGeom/ShannonAwgnCapacityStandalone.lean
lean lean/OptimalTransportInfoGeom/McmcDetailedBalanceStandalone.lean
lean lean/OptimalTransportInfoGeom/JensenBregmanDivergenceStandalone.lean
lean lean/OptimalTransportInfoGeom/FokkerPlanckOrnsteinUhlenbeckStandalone.lean
lean lean/OptimalTransportInfoGeom/ChernoffHoeffdingTailStandalone.lean
lean lean/OptimalTransportInfoGeom/CramerChernoffLargeDeviationsStandalone.lean
lean lean/OptimalTransportInfoGeom/MartingaleDoobAzumaStopStandalone.lean
lean lean/OptimalTransportInfoGeom/VonNeumannMinimaxGameStandalone.lean
lean lean/OptimalTransportInfoGeom/KullbackLeiblerSanovExponentStandalone.lean
lean lean/OptimalTransportInfoGeom/FisherRaoHellingerGeodesicStandalone.lean
lean lean/OptimalTransportInfoGeom/Wasserstein1KantorovichDualStandalone.lean
lean lean/OptimalTransportInfoGeom/SinkhornEntropicRegularizedOtStandalone.lean
lean lean/OptimalTransportInfoGeom/RenyisAlphaDivergenceStandalone.lean
lean lean/OptimalTransportInfoGeom/McdiarmidBoundedDiffsStandalone.lean
lean lean/OptimalTransportInfoGeom/FannesAudenaertQuantumEntStandalone.lean
lean lean/OptimalTransportInfoGeom/TalagrandConvexDistanceStandalone.lean
lean lean/OptimalTransportInfoGeom/HolevoQuantumCapacityStandalone.lean
lean lean/OptimalTransportInfoGeom/BorellTisGaussianConcStandalone.lean
lean lean/OptimalTransportInfoGeom/GirsanovCameronMartinStandalone.lean
lean lean/OptimalTransportInfoGeom/SchumacherQuantumCompressStandalone.lean
lean lean/OptimalTransportInfoGeom/DudleyEntropyIntegralStandalone.lean
lean lean/OptimalTransportInfoGeom/FeynmanKacPathSemigroupStandalone.lean
lean lean/OptimalTransportInfoGeom/LevyKhintchineInfDivStandalone.lean
lean lean/OptimalTransportInfoGeom/DoobMartingaleOptimalStandalone.lean
lean lean/OptimalTransportInfoGeom/FordFulkersonMaxFlowStandalone.lean
lean lean/OptimalTransportInfoGeom/AzumaHoeffdingMartingaleStandalone.lean
lean lean/OptimalTransportInfoGeom/BorelCantelliTailStandalone.lean
lean lean/OptimalTransportInfoGeom/DeFinettiExchangeableStandalone.lean
lean lean/OptimalTransportInfoGeom/KolmogorovZeroOneStandalone.lean
lean lean/OptimalTransportInfoGeom/LawIteratedLogWalkStandalone.lean
lean lean/OptimalTransportInfoGeom/HewittSavageSymmetryStandalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Detailed Specifications

Full derivations, boundary analyses, and numerical verification tables are documented in [`docs/`](docs/).
