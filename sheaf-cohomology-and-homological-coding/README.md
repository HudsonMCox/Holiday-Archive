# Cellular Sheaf Cohomology, High-Dimensional Expanders & Homological Coding — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers covering 3-way $O(2)$ cellular sheaf cohomology phase trichotomies, Byzantine-resilient $SO(2)$ synchronization, Singer hypergraph-product single-shot homological LDPC codes, and Garland/Oppenheim high-dimensional expanders (HDXs) with sparse Paley 2-complexes.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 90 Lean 4 modules.
- **Clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or constructive).
- **Zero external Rust crates** in all 45 numerical verifiers.

---

## Directory Structure

```text
sheaf-cohomology-and-homological-coding/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated kernel, axiom, hygiene & Rust verifier
├── lean/
│   ├── SheafHomologicalCoding.lean
│   └── SheafHomologicalCoding/
│   │   ├── CellularSheafMathlib.lean
│   │   ├── CellularSheafStandalone.lean
│   │   ├── HomologicalLdpcMathlib.lean
│   │   ├── HomologicalLdpcStandalone.lean
│   │   ├── HighDimExpandersMathlib.lean
│   │   ├── HighDimExpandersStandalone.lean
│   │   ├── TamoBargLrcMathlib.lean
│   │   ├── TamoBargLrcStandalone.lean
│   │   ├── HermitianAgCodesMathlib.lean
│   │   ├── HermitianAgCodesStandalone.lean
│   │   ├── MatroidHodgeMathlib.lean
│   │   ├── MatroidHodgeStandalone.lean
│   │   ├── StabilizerCliffordQecMathlib.lean
│   │   ├── StabilizerCliffordQecStandalone.lean
│   │   ├── SymbolicRllEntropyMathlib.lean
│   │   ├── SymbolicRllEntropyStandalone.lean
│   │   ├── EllipticCurveHasseMathlib.lean
│   │   ├── EllipticCurveHasseStandalone.lean
│   │   ├── RamanujanPaleyExpanderMathlib.lean
│   │   ├── RamanujanPaleyExpanderStandalone.lean
│   │   ├── ArikanPolarCodingMathlib.lean
│   │   ├── ArikanPolarCodingStandalone.lean
│   │   ├── BchBerlekampMasseyMathlib.lean
│   │   ├── BchBerlekampMasseyStandalone.lean
│   │   ├── ShannonHuffmanKraftMathlib.lean
│   │   ├── ShannonHuffmanKraftStandalone.lean
│   │   ├── CheegerIsoperimetricSpectralMathlib.lean
│   │   ├── CheegerIsoperimetricSpectralStandalone.lean
│   │   ├── ReedSolomonMdsMathlib.lean
│   │   ├── ReedSolomonMdsStandalone.lean
│   │   ├── KirchhoffMatrixTreeMathlib.lean
│   │   ├── KirchhoffMatrixTreeStandalone.lean
│   │   ├── EulerPolyhedraGenusMathlib.lean
│   │   ├── EulerPolyhedraGenusStandalone.lean
│   │   ├── GaloisFieldFftNttMathlib.lean
│   │   ├── GaloisFieldFftNttStandalone.lean
│   │   ├── BrouwerDegreeWindingMathlib.lean
│   │   ├── BrouwerDegreeWindingStandalone.lean
│   │   ├── MinkowskiGeometryNumbersMathlib.lean
│   │   ├── MinkowskiGeometryNumbersStandalone.lean
│   │   ├── GershgorinBirkhoffDoublyStochasticMathlib.lean
│   │   ├── GershgorinBirkhoffDoublyStochasticStandalone.lean
│   │   ├── SmithNormalFormTorsionMathlib.lean
│   │   ├── SmithNormalFormTorsionStandalone.lean
│   │   ├── RiemannHurwitzBranchingMathlib.lean
│   │   ├── RiemannHurwitzBranchingStandalone.lean
│   │   ├── MinkowskiWeylPolytopeFarkasMathlib.lean
│   │   ├── MinkowskiWeylPolytopeFarkasStandalone.lean
│   │   ├── DeRhamMayerVietorisCohomologyMathlib.lean
│   │   ├── DeRhamMayerVietorisCohomologyStandalone.lean
│   │   ├── TutteDeletionContractionMatroidMathlib.lean
│   │   ├── TutteDeletionContractionMatroidStandalone.lean
│   │   ├── KunnethProductCohomologyMathlib.lean
│   │   ├── KunnethProductCohomologyStandalone.lean
│   │   ├── SimplicialCupProductCohomologyMathlib.lean
│   │   ├── SimplicialCupProductCohomologyStandalone.lean
│   │   ├── MorseInequalitiesHandlebodyMathlib.lean
│   │   ├── MorseInequalitiesHandlebodyStandalone.lean
│   │   ├── BorsukUlamSpernerParityMathlib.lean
│   │   ├── BorsukUlamSpernerParityStandalone.lean
│   │   ├── ErdosKoRadoIntersectingMathlib.lean
│   │   ├── ErdosKoRadoIntersectingStandalone.lean
│   │   ├── DilworthPosetAntichainMathlib.lean
│   │   ├── DilworthPosetAntichainStandalone.lean
│   │   ├── KruskalKatonaShadowMathlib.lean
│   │   ├── KruskalKatonaShadowStandalone.lean
│   │   ├── SzemerediRegularityGraphMathlib.lean
│   │   ├── SzemerediRegularityGraphStandalone.lean
│   │   ├── KochenSpeckerContextualityMathlib.lean
│   │   ├── KochenSpeckerContextualityStandalone.lean
│   │   ├── KitaevToricCodeAnyonMathlib.lean
│   │   ├── KitaevToricCodeAnyonStandalone.lean
│   │   ├── LovaszLocalLemmaSatMathlib.lean
│   │   ├── LovaszLocalLemmaSatStandalone.lean
│   │   ├── ErdosSzekeresMonotoneMathlib.lean
│   │   ├── ErdosSzekeresMonotoneStandalone.lean
│   │   ├── HasseBoundEllipticFpMathlib.lean
│   │   ├── HasseBoundEllipticFpStandalone.lean
│   │   ├── PruferCayleyTreesMathlib.lean
│   │   ├── PruferCayleyTreesStandalone.lean
│   │   ├── VanDerWaerdenApMathlib.lean
│   │   ├── VanDerWaerdenApStandalone.lean
│   │   ├── SylowPSubgroupMathlib.lean
│   │   ├── SylowPSubgroupStandalone.lean
│   │   ├── WedderburnArtinSimpleMathlib.lean
│   │   ├── WedderburnArtinSimpleStandalone.lean
│   │   ├── GaloisCorrespondenceS3Mathlib.lean
│   │   ├── GaloisCorrespondenceS3Standalone.lean
│   │   ├── GroebnerBuchbergerIdealMathlib.lean
│   │   ├── GroebnerBuchbergerIdealStandalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`sheaf_homological_coding_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── cellular_sheaf_verifier.rs
│   │       ├── homological_ldpc_verifier.rs
│   │       ├── high_dim_expanders_verifier.rs
│   │       ├── tamo_barg_lrc_verifier.rs
│   │       ├── hermitian_ag_codes_verifier.rs
│   │       ├── matroid_hodge_verifier.rs
│   │       ├── stabilizer_clifford_qec_verifier.rs
│   │       ├── symbolic_rll_entropy_verifier.rs
│   │       ├── elliptic_curve_hasse_verifier.rs
│   │       ├── ramanujan_paley_expander_verifier.rs
│   │       ├── arikan_polar_coding_verifier.rs
│   │       ├── bch_berlekamp_massey_verifier.rs
│   │       ├── shannon_huffman_kraft_verifier.rs
│   │       ├── cheeger_isoperimetric_spectral_verifier.rs
│   │       ├── reed_solomon_mds_verifier.rs
│   │       ├── kirchhoff_matrix_tree_verifier.rs
│   │       ├── euler_polyhedra_genus_verifier.rs
│   │       ├── galois_field_fft_ntt_verifier.rs
│   │       ├── brouwer_degree_winding_verifier.rs
│   │       ├── minkowski_geometry_numbers_verifier.rs
│   │       ├── birkhoff_von_neumann_verifier.rs
│   │       ├── smith_normal_form_torsion_verifier.rs
│   │       ├── riemann_hurwitz_branching_verifier.rs
│   │       ├── minkowski_weyl_farkas_verifier.rs
│   │       ├── mayer_vietoris_cohomology_verifier.rs
│   │       ├── tutte_deletion_contraction_verifier.rs
│   │       ├── kunneth_product_cohomology_verifier.rs
│   │       ├── simplicial_cup_product_verifier.rs
│   │       ├── morse_inequalities_torus_verifier.rs
│   │       ├── sperner_borsuk_ulam_verifier.rs
│   │       ├── erdos_ko_rado_verifier.rs
│   │       ├── dilworth_poset_antichain_verifier.rs
│   │       ├── kruskal_katona_shadow_verifier.rs
│   │       ├── szemeredi_regularity_graph_verifier.rs
│   │       ├── kochen_specker_contextuality_verifier.rs
│   │       ├── kitaev_toric_code_anyon_verifier.rs
│   │       ├── lovasz_local_lemma_verifier.rs
│   │       ├── szekeres_erdos_monotone_verifier.rs
│   │       ├── hasse_bound_elliptic_fp_verifier.rs
│   │       ├── prufer_cayley_trees_verifier.rs
│   │       ├── van_der_waerden_ap_verifier.rs
│   │       ├── sylow_p_subgroup_verifier.rs
│   │       ├── wedderburn_artin_simple_verifier.rs
│   │       ├── galois_correspondence_s3_verifier.rs
│   │       ├── groebner_buchberger_ideal_verifier.rs
│   └── results/
│   │       ├── cellular_sheaf_audit.json
│   │       ├── homological_ldpc_audit.json
│   │       ├── high_dim_expanders_audit.json
│   │       ├── tamo_barg_lrc_audit.json
│   │       ├── hermitian_ag_codes_audit.json
│   │       ├── matroid_hodge_audit.json
│   │       ├── stabilizer_clifford_qec_audit.json
│   │       ├── symbolic_rll_entropy_audit.json
│   │       ├── elliptic_curve_hasse_audit.json
│   │       ├── ramanujan_paley_expander_audit.json
│   │       ├── arikan_polar_coding_audit.json
│   │       ├── bch_berlekamp_massey_audit.json
│   │       ├── shannon_huffman_kraft_audit.json
│   │       ├── cheeger_isoperimetric_spectral_audit.json
│   │       ├── reed_solomon_mds_audit.json
│   │       ├── kirchhoff_matrix_tree_audit.json
│   │       ├── euler_polyhedra_genus_audit.json
│   │       ├── galois_field_fft_ntt_audit.json
│   │       ├── brouwer_degree_winding_audit.json
│   │       ├── minkowski_geometry_numbers_audit.json
│   │       ├── birkhoff_von_neumann_audit.json
│   │       ├── smith_normal_form_torsion_audit.json
│   │       ├── riemann_hurwitz_branching_audit.json
│   │       ├── minkowski_weyl_farkas_audit.json
│   │       ├── mayer_vietoris_cohomology_audit.json
│   │       ├── tutte_deletion_contraction_audit.json
│   │       ├── kunneth_product_cohomology_audit.json
│   │       ├── simplicial_cup_product_audit.json
│   │       ├── morse_inequalities_torus_audit.json
│   │       ├── sperner_borsuk_ulam_audit.json
│   │       ├── erdos_ko_rado_audit.json
│   │       ├── dilworth_poset_antichain_audit.json
│   │       ├── kruskal_katona_shadow_audit.json
│   │       ├── szemeredi_regularity_graph_audit.json
│   │       ├── kochen_specker_contextuality_audit.json
│   │       ├── kitaev_toric_code_anyon_audit.json
│   │       ├── lovasz_local_lemma_audit.json
│   │       ├── szekeres_erdos_monotone_audit.json
│   │       ├── hasse_bound_elliptic_fp_audit.json
│   │       ├── prufer_cayley_trees_audit.json
│   │       ├── van_der_waerden_ap_audit.json
│   │       ├── sylow_p_subgroup_audit.json
│   │       ├── wedderburn_artin_simple_audit.json
│   │       ├── galois_correspondence_s3_audit.json
│   │       ├── groebner_buchberger_ideal_audit.json
└── docs/
│   ├── CELLULAR_SHEAF_SYNC_SPEC.md
│   ├── HOMOLOGICAL_LDPC_ECC_SPEC.md
│   ├── HIGH_DIM_EXPANDER_SPEC.md
│   ├── TAMO_BARG_LRC_STORAGE_SPEC.md
│   ├── HERMITIAN_AG_CODES_SPEC.md
│   ├── MATROID_HODGE_SAMPLER_SPEC.md
│   ├── STABILIZER_CLIFFORD_QEC_SPEC.md
│   ├── SYMBOLIC_RLL_ENTROPY_SPEC.md
│   ├── ELLIPTIC_CURVE_HASSE_SPEC.md
│   ├── RAMANUJAN_PALEY_EXPANDER_SPEC.md
│   ├── ARIKAN_POLAR_CODING_SPEC.md
│   ├── BCH_BERLEKAMP_MASSEY_SPEC.md
│   ├── SHANNON_HUFFMAN_KRAFT_SPEC.md
│   ├── CHEEGER_ISOPERIMETRIC_SPECTRAL_SPEC.md
│   ├── REED_SOLOMON_MDS_SPEC.md
│   ├── KIRCHHOFF_MATRIX_TREE_SPEC.md
│   ├── EULER_POLYHEDRA_GENUS_SPEC.md
│   ├── GALOIS_FIELD_FFT_NTT_SPEC.md
│   ├── BROUWER_DEGREE_WINDING_SPEC.md
│   ├── MINKOWSKI_GEOMETRY_NUMBERS_SPEC.md
│   ├── BIRKHOFF_VON_NEUMANN_SPEC.md
│   ├── SMITH_NORMAL_FORM_TORSION_SPEC.md
│   ├── RIEMANN_HURWITZ_BRANCHING_SPEC.md
│   ├── MINKOWSKI_WEYL_FARKAS_SPEC.md
│   ├── DE_RHAM_MAYER_VIETORIS_COHOMOLOGY_SPEC.md
│   ├── TUTTE_DELETION_CONTRACTION_MATROID_SPEC.md
│   ├── KUNNETH_PRODUCT_COHOMOLOGY_SPEC.md
│   ├── SIMPLICIAL_CUP_PRODUCT_COHOMOLOGY_SPEC.md
│   ├── MORSE_INEQUALITIES_HANDLEBODY_SPEC.md
│   ├── BORSUK_ULAM_SPERNER_PARITY_SPEC.md
│   ├── ERDOS_KO_RADO_INTERSECTING_SPEC.md
│   ├── DILWORTH_POSET_ANTICHAIN_SPEC.md
│   ├── KRUSKAL_KATONA_SHADOW_SPEC.md
│   ├── SZEMEREDI_REGULARITY_GRAPH_SPEC.md
│   ├── KOCHEN_SPECKER_CONTEXTUALITY_SPEC.md
│   ├── KITAEV_TORIC_CODE_ANYON_SPEC.md
│   ├── LOVASZ_LOCAL_LEMMA_SAT_SPEC.md
│   ├── ERDOS_SZEKERES_MONOTONE_SPEC.md
│   ├── HASSE_BOUND_ELLIPTIC_FP_SPEC.md
│   ├── PRUFER_CAYLEY_TREES_SPEC.md
│   ├── VAN_DER_WAERDEN_AP_SPEC.md
│   ├── SYLOW_P_SUBGROUP_SPEC.md
│   ├── WEDDERBURN_ARTIN_SIMPLE_SPEC.md
│   ├── GALOIS_CORRESPONDENCE_S3_SPEC.md
│   ├── GROEBNER_BUCHBERGER_IDEAL_SPEC.md
```

---

## Formal Lean 4 Modules (598 Mathlib4 + 695 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Scope & Numerical Verification |
| :--- | :--- | :--- |
| [`CellularSheafMathlib.lean`](lean/SheafHomologicalCoding/CellularSheafMathlib.lean) + [`CellularSheafStandalone.lean`](lean/SheafHomologicalCoding/CellularSheafStandalone.lean) | 18 Mathlib4 / 22 Standalone | 3-way $O(2)$ sheaf cohomology trichotomy, `100%` vs `50%` heterophilic anti-oversmoothing, `100%` Byzantine $H^1$ Precision & Recall (`TP=19/FP=0/FN=0`, `52.4x` lower $SO(2)$ sync RMSE, `5,129x` frustration cut), `10x10` + `8x8` + two `6x6` SOS certs. |
| [`HomologicalLdpcMathlib.lean`](lean/SheafHomologicalCoding/HomologicalLdpcMathlib.lean) + [`HomologicalLdpcStandalone.lean`](lean/SheafHomologicalCoding/HomologicalLdpcStandalone.lean) | 18 Mathlib4 / 22 Standalone | Singer $PG(2,4)\times PG(2,4)$ hypergraph-product CSS complex (`N=882`, `k=242`, `H_X H_Z^T=0`), Sipser–Spielman zero-4-cycle expander (`100%` vs `0%` trapping-set), $H^2$ single-shot ECC (`100%` decode / `0` residual errors under `9.5%` syndrome noise, zero re-reads), two `10x10` + `8x8` + `6x6` SOS certs. |
| [`HighDimExpandersMathlib.lean`](lean/SheafHomologicalCoding/HighDimExpandersMathlib.lean) + [`HighDimExpandersStandalone.lean`](lean/SheafHomologicalCoding/HighDimExpandersStandalone.lean) | 32 Mathlib4 / 27 Standalone | Exact weighted two-cluster extremizer $K_{m,m}^{(2)}(\alpha)$ simultaneously saturating Oppenheim trickling-down, Kaufman–Oppenheim $M_1^+$, and triangle Down-Up walks (`3.89e-16`), sparse Paley 2-complexes $P^{(2)}(29)$ (`9.00x` sparse, `45.8x–52.0x` better mixing, `17.0x` 3-body Garland attention margin over softmax), `10x10` + `8x8` + two `6x6` SOS certs. |
| [`TamoBargLrcMathlib.lean`](lean/SheafHomologicalCoding/TamoBargLrcMathlib.lean) + [`TamoBargLrcStandalone.lean`](lean/SheafHomologicalCoding/TamoBargLrcStandalone.lean) | 18 Mathlib4 / 21 Standalone | Tamo–Barg multiplicative-coset LRC saturating the Gopalan bound on byte-native Fermat-prime $\mathbb{F}_{257}$ `[32, 18, r=3, d=10]` (`6.00x` exact wire repair-bandwidth cut, `7.67x` 4 KiB shard / `14.68x` raw symbol repair speedup vs Reed–Solomon, surviving ANY 9 simultaneous or 11 distributed failures), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HermitianAgCodesMathlib.lean`](lean/SheafHomologicalCoding/HermitianAgCodesMathlib.lean) + [`HermitianAgCodesStandalone.lean`](lean/SheafHomologicalCoding/HermitianAgCodesStandalone.lean) | 19 Mathlib4 / 21 Standalone | Algebraic-Geometric Goppa codes on maximal Hermitian curves $\mathcal{H}_q(\mathbb{F}_{q^2})$ saturating Hasse–Weil (`n=q^3`: `2x/3x/4x` longer than Reed–Solomon on $\mathbb{F}_4/\mathbb{F}_9/\mathbb{F}_{16}$), 4-bit $\mathbb{F}_{16}$ `[64, 42, d>=17]` surviving `16`-shard contiguous bursts (`3.20x` vs striped RS) + exact Berlekamp–Welch `t=5` decoding (`201.8 us`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`MatroidHodgeMathlib.lean`](lean/SheafHomologicalCoding/MatroidHodgeMathlib.lean) + [`MatroidHodgeStandalone.lean`](lean/SheafHomologicalCoding/MatroidHodgeStandalone.lean) | 19 Mathlib4 / 19 Standalone | Combinatorial Hodge–Riemann $(1, n-1)$ Lorentzian signature (pinpointing sharp $C_4(\eta)$ wall $\eta_c = 3/4$), Mason ultra-log-concavity, and ALOV $\lambda_2 \le 1 - 1/r$ basis-exchange walks (`24.4x–34.0x` lower 20-step TV vs Metropolis on graphic $M(K_4), M(W_5), M(K_5)$), `16/16` live proofs, `10x10` + `8x8` + two `6x6` SOS certs. |
| [`StabilizerCliffordQecMathlib.lean`](lean/SheafHomologicalCoding/StabilizerCliffordQecMathlib.lean) + [`StabilizerCliffordQecStandalone.lean`](lean/SheafHomologicalCoding/StabilizerCliffordQecStandalone.lean) | 20 Mathlib4 / 19 Standalone | Gottesman–Knill $Sp(2n,\mathbb{F}_2)$ Clifford stabilizer algebra & exact QEC (`[[5,1,3]]` Laflamme `15/15` & `[[7,1,3]]` Steane `21/21` unique syndromes, `388.6x` faster than $2^n$ statevector at `n=16`, `29.21 us` at `n=64` with `0` symplectic errors, `[[4,1,3]]` Quantum Hamming wall), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SymbolicRllEntropyMathlib.lean`](lean/SheafHomologicalCoding/SymbolicRllEntropyMathlib.lean) + [`SymbolicRllEntropyStandalone.lean`](lean/SheafHomologicalCoding/SymbolicRllEntropyStandalone.lean) | 11 Mathlib4 / 14 Standalone | Symbolic Dynamics, Perron–Frobenius topological entropy ($\phi$ err `2.220e-16`), exact Shannon–Parry maximal-entropy Markov measure matching $h_{\mathrm{top}} = 0.694242$ bits to `1.110e-16` vs suboptimal uniform (`0.666667`), industrial `(1,3)`/`(2,7)`-RLL ACH capacity & `R=2/3` impossibility wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`EllipticCurveHasseMathlib.lean`](lean/SheafHomologicalCoding/EllipticCurveHasseMathlib.lean) + [`EllipticCurveHasseStandalone.lean`](lean/SheafHomologicalCoding/EllipticCurveHasseStandalone.lean) | 15 Mathlib4 / 20 Standalone | Elliptic curve group law $E(\mathbb{F}_p)$ & Hasse–Weil theorem (`46,656` exhaustive triples on $E(\mathbb{F}_{29})$ with `0` associativity/commutativity violations; `0` Hasse–Weil violations across `secp256k1` family $p=31..509$; singular cuspidal $\Delta=0$ wall), `10x10` + `8x8` + `6x6` SOS certs. |
| [`RamanujanPaleyExpanderMathlib.lean`](lean/SheafHomologicalCoding/RamanujanPaleyExpanderMathlib.lean) + [`RamanujanPaleyExpanderStandalone.lean`](lean/SheafHomologicalCoding/RamanujanPaleyExpanderStandalone.lean) | 8 Mathlib4 / 16 Standalone | Paley Ramanujan expander $P(29)$ ($d=14$, exact $\lambda = (1+\sqrt{29})/2 = 3.192582$, `err = 1.33e-15` strictly below $2\sqrt{13} = 7.2111$), `0/144` Expander Mixing Lemma violations (`max ratio = 0.3727`), barbell bottleneck wall (`80.8x` worse spectral gap), `10x10` + `8x8` + `6x6` SOS certs. |
| [`ArikanPolarCodingMathlib.lean`](lean/SheafHomologicalCoding/ArikanPolarCodingMathlib.lean) + [`ArikanPolarCodingStandalone.lean`](lean/SheafHomologicalCoding/ArikanPolarCodingStandalone.lean) | 13 Mathlib4 / 14 Standalone | Arikan BEC($0.40$) channel polarization ($N=1024$: `1.11e-16` martingale capacity conservation, `628/1024` polarized subchannels), `3.12x` higher throughput than repetition coding at $P_e \le 10^{-3}$ (`0.3906` vs `0.1250`), Shannon converse wall ($R=0.70 > C=0.60$, Bhattacharyya sum `102.07`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BchBerlekampMasseyMathlib.lean`](lean/SheafHomologicalCoding/BchBerlekampMasseyMathlib.lean) + [`BchBerlekampMasseyStandalone.lean`](lean/SheafHomologicalCoding/BchBerlekampMasseyStandalone.lean) | 15 Mathlib4 / 17 Standalone | Reed–Solomon `[15, 9, 7]` over $\mathbb{F}_{16}$ saturating Singleton MDS (`wt(g) = 7 = n - k + 1`), Berlekamp–Massey + Chien + Forney decoding **455/455 (`100.0%`)** of ALL triple-symbol error patterns, beyond-radius `e = 4 > t = 3` wall (`0/65` recovered), `10x10` + `8x8` + `6x6` SOS certs. |
| [`ShannonHuffmanKraftMathlib.lean`](lean/SheafHomologicalCoding/ShannonHuffmanKraftMathlib.lean) + [`ShannonHuffmanKraftStandalone.lean`](lean/SheafHomologicalCoding/ShannonHuffmanKraftStandalone.lean) | 11 Mathlib4 / 12 Standalone | Shannon source coding entropy & Kraft–McMillan optimality: dyadic Huffman zero-redundancy match (`L = H = 1.875 bits`, gap `0.00e0`, Kraft `1.0` err `0.00e0`), skewed 8-symbol `17.00%` savings (`H <= L < H + 1`), sub-entropy Kraft violation wall (`13/8 = 1.625 > 1`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`CheegerIsoperimetricSpectralMathlib.lean`](lean/SheafHomologicalCoding/CheegerIsoperimetricSpectralMathlib.lean) + [`CheegerIsoperimetricSpectralStandalone.lean`](lean/SheafHomologicalCoding/CheegerIsoperimetricSpectralStandalone.lean) | 12 Mathlib4 / 13 Standalone | Cheeger–Alon–Milman spectral isoperimetric sandwich ($\lambda_2 / 2 \le h \le \sqrt{2\lambda_2}$): exact lower saturation on $K_8$ (`0.00e0` err) & $Q_3$ (`5.55e-17` err), interior $C_{12}$ sandwich (`0.0670 <= 0.1667 <= 0.5176`), disconnected $K_4 \sqcup K_4$ wall ($\lambda_2 = 5.55\mathrm{e-}17, h = 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`ReedSolomonMdsMathlib.lean`](lean/SheafHomologicalCoding/ReedSolomonMdsMathlib.lean) + [`ReedSolomonMdsStandalone.lean`](lean/SheafHomologicalCoding/ReedSolomonMdsStandalone.lean) | 14 Mathlib4 / 14 Standalone | Reed–Solomon $\mathrm{RS}(16, 10)$ MDS codes over Fermat prime $\mathbb{F}_{257}$ (Singleton $d = 7$ exact witness; `100/100` exact Lagrange recovery under maximum `t = 6` erasures), `t = 7 > 6` erasure-threshold wall (`257` distinct codewords agree on all 9 surviving coordinates), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KirchhoffMatrixTreeMathlib.lean`](lean/SheafHomologicalCoding/KirchhoffMatrixTreeMathlib.lean) + [`KirchhoffMatrixTreeStandalone.lean`](lean/SheafHomologicalCoding/KirchhoffMatrixTreeStandalone.lean) | 14 Mathlib4 / 14 Standalone | Kirchhoff Matrix-Tree Theorem & Cayley $n^{n-2}$ ($K_3..K_8$ through `262,144`, `max_err = 2.33e-10`; exact brute-force parity on $W_5 = 45, K_{3,3} = 81$, plus $Q_3 = 384$ & Petersen `2,000`), disconnected $K_4 \sqcup K_4$ zero-cofactor wall (`det = 0.000e0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`EulerPolyhedraGenusMathlib.lean`](lean/SheafHomologicalCoding/EulerPolyhedraGenusMathlib.lean) + [`EulerPolyhedraGenusStandalone.lean`](lean/SheafHomologicalCoding/EulerPolyhedraGenusStandalone.lean) | 12 Mathlib4 / 16 Standalone | Euler–Poincaré polyhedral formula & Descartes total angular defect across all 5 Platonic solids + $C_{60}$ fullerene ($\chi = 2$, defect err `7.11e-15`, $C_{60}$ `1.78e-14`), $T^2$ ($\chi = 0$) & $g = 2$ double torus ($\chi = -2$), toroidal $K_7$ non-planarity wall (`E = 21 > 3V - 6 = 15`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaloisFieldFftNttMathlib.lean`](lean/SheafHomologicalCoding/GaloisFieldFftNttMathlib.lean) + [`GaloisFieldFftNttStandalone.lean`](lean/SheafHomologicalCoding/GaloisFieldFftNttStandalone.lean) | 15 Mathlib4 / 16 Standalone | Exact Number-Theoretic Transform (`NTT`) over Proth prime $\mathbb{F}_{998244353}$ ($119 \cdot 2^{23} + 1$: `0/256` schoolbook convolution mismatches, exact finite-field Parseval), non-NTT prime $10^9+7$ ($v_2 = 1$, no 4th root) & cyclic wrap-around aliasing (`247` vs `56,332,224`) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`BrouwerDegreeWindingMathlib.lean`](lean/SheafHomologicalCoding/BrouwerDegreeWindingMathlib.lean) + [`BrouwerDegreeWindingStandalone.lean`](lean/SheafHomologicalCoding/BrouwerDegreeWindingStandalone.lean) | 8 Mathlib4 / 14 Standalone | Brouwer topological degree, Cauchy argument principle winding number & Rouché homotopy invariance across complex polynomial roots, boundary-zero singularity & non-analytic fold cancellation walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`MinkowskiGeometryNumbersMathlib.lean`](lean/SheafHomologicalCoding/MinkowskiGeometryNumbersMathlib.lean) + [`MinkowskiGeometryNumbersStandalone.lean`](lean/SheafHomologicalCoding/MinkowskiGeometryNumbersStandalone.lean) | 10 Mathlib4 / 12 Standalone | Minkowski convex body theorem ($\operatorname{vol}(K) > 2^n \det(\Lambda)$ guarantees nonzero lattice point), Blichfeldt pigeonhole volume bound & Hermite short-vector inequality, sub-threshold/non-centrally-symmetric lattice-free body wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GershgorinBirkhoffDoublyStochasticMathlib.lean`](lean/SheafHomologicalCoding/GershgorinBirkhoffDoublyStochasticMathlib.lean) + [`GershgorinBirkhoffDoublyStochasticStandalone.lean`](lean/SheafHomologicalCoding/GershgorinBirkhoffDoublyStochasticStandalone.lean) | 6 Mathlib4 / 15 Standalone | Birkhoff–von Neumann polytope decomposition of $4 \times 4$ doubly stochastic matrices into sparse permutation vertices within Carathéodory bound $n^2 - 2n + 2 = 10$ (exact reconstruction), non-bistochastic column-defect & Hall matching boundary counterexample, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SmithNormalFormTorsionMathlib.lean`](lean/SheafHomologicalCoding/SmithNormalFormTorsionMathlib.lean) + [`SmithNormalFormTorsionStandalone.lean`](lean/SheafHomologicalCoding/SmithNormalFormTorsionStandalone.lean) | 12 Mathlib4 / 14 Standalone | Exact `i128` integer Smith Normal Form $U A V = \operatorname{diag}(1, 2, 6, 12)$ ($\det U = \det V = 1$, exact torsion order `144`) & $\mathbb{R}P^2$ torsion $H_1(\mathbb{R}P^2; \mathbb{Z}) = \mathbb{Z}/2\mathbb{Z}$, $\mathbb{Q}$-field blindness ($H_1(\mathbb{R}P^2; \mathbb{Q}) = 0$) & non-unimodular $\det W = 2$ (`288` vs `144`) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`RiemannHurwitzBranchingMathlib.lean`](lean/SheafHomologicalCoding/RiemannHurwitzBranchingMathlib.lean) + [`RiemannHurwitzBranchingStandalone.lean`](lean/SheafHomologicalCoding/RiemannHurwitzBranchingStandalone.lean) | 15 Mathlib4 / 18 Standalone | Exact `i64` Riemann–Hurwitz ramification across 9 hyperelliptic covers, 12 smooth Fermat curves $g = (n-1)(n-2)/2$ & 10 étale torus covers, odd-ramification parity obstruction (`2g-2 = -3`) & nodal cubic wall ($p_a = 1$ vs $p_g = 0$, $\delta = 1$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`MinkowskiWeylPolytopeFarkasMathlib.lean`](lean/SheafHomologicalCoding/MinkowskiWeylPolytopeFarkasMathlib.lean) + [`MinkowskiWeylPolytopeFarkasStandalone.lean`](lean/SheafHomologicalCoding/MinkowskiWeylPolytopeFarkasStandalone.lean) | 12 Mathlib4 / 15 Standalone | Exact `i64` Farkas Lemma alternative (primal witness $A[1,2]^T = [5,4]$ with `0/441` dual viol) & Minkowski–Weyl cross-polytope V-rep/H-rep (`8` active incidences), infeasible cone Farkas certificate wall ($y = [2, -1]$ gives $A^T y = [0, 3] \ge 0, b_2^T y = -2 < 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`DeRhamMayerVietorisCohomologyMathlib.lean`](lean/SheafHomologicalCoding/DeRhamMayerVietorisCohomologyMathlib.lean) + [`DeRhamMayerVietorisCohomologyStandalone.lean`](lean/SheafHomologicalCoding/DeRhamMayerVietorisCohomologyStandalone.lean) | 16 Mathlib4 / 17 Standalone | Simplicial Mayer–Vietoris long exact sequence & exact integer chain-complex Betti gluing on $S^2$ (`(1,0,1)`, $\chi=2$) and $T^2$ (`(1,2,1)`, $\chi=0$, $\partial_1\partial_2 = 0$, `MV_chi_err = 0`), missing-connecting-$\delta$ naive additive gluing wall (misses $b_2(S^2)=1$ & $b_2(T^2)=1$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`TutteDeletionContractionMatroidMathlib.lean`](lean/SheafHomologicalCoding/TutteDeletionContractionMatroidMathlib.lean) + [`TutteDeletionContractionMatroidStandalone.lean`](lean/SheafHomologicalCoding/TutteDeletionContractionMatroidStandalone.lean) | 16 Mathlib4 / 17 Standalone | Exact integer Tutte polynomial deletion–contraction & matroid specializations on self-dual $K_4$ (`0/36` grid mismatches, `16` Cayley trees, `38` forests, `24` acyclic orientations, $P_{K_4}(3)=0, P_{K_4}(4)=24$), bridge-recursion ($P_4$ err `9`) & non-self-dual diamond ($24 \ne 14$, gap `10`) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KunnethProductCohomologyMathlib.lean`](lean/SheafHomologicalCoding/KunnethProductCohomologyMathlib.lean) + [`KunnethProductCohomologyStandalone.lean`](lean/SheafHomologicalCoding/KunnethProductCohomologyStandalone.lean) | 15 Mathlib4 / 17 Standalone | Exact Künneth product cohomology over $\mathbb{Q}$ & Poincaré polynomial multiplication across $T^2, T^3, S^2\times S^1, S^2\times S^2, T^2\times S^2$ (exact Euler multiplicativity & Poincaré duality), integral $\mathbb{Z}$-torsion wall ($\mathrm{Tor}_1^{\mathbb{Z}}(\mathbb{Z}/2,\mathbb{Z}/2)=\mathbb{Z}/2$ in $H_3(\mathbb{R}P^2 \times \mathbb{R}P^2; \mathbb{Z})$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SimplicialCupProductCohomologyMathlib.lean`](lean/SheafHomologicalCoding/SimplicialCupProductCohomologyMathlib.lean) + [`SimplicialCupProductCohomologyStandalone.lean`](lean/SheafHomologicalCoding/SimplicialCupProductCohomologyStandalone.lean) | 14 Mathlib4 / 17 Standalone | Exact integer Alexander–Whitney simplicial cup product on triangulated $T^2$ ($\partial_2[T^2]=0, \delta\alpha=\delta\beta=0$, graded-commutative $\langle \alpha \smile \beta, [T^2] \rangle = +1 = -\langle \beta \smile \alpha, [T^2] \rangle$, $\det = +1$), Betti-degenerate wedge $S^2 \vee S^1 \vee S^1$ wall (same `(1,2,1)` Betti yet $\det = 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`MorseInequalitiesHandlebodyMathlib.lean`](lean/SheafHomologicalCoding/MorseInequalitiesHandlebodyMathlib.lean) + [`MorseInequalitiesHandlebodyStandalone.lean`](lean/SheafHomologicalCoding/MorseInequalitiesHandlebodyStandalone.lean) | 11 Mathlib4 / 14 Standalone | Morse theory on standing 2-torus $T^2$ (`4` non-degenerate critical points `c = (1, 2, 1)`, Euler `1 - 2 + 1 = 0`, grad err `4.90e-16`, exact Hessian determinants `+4, -2, +4`) & strong Morse polynomial $(2+2t)-(1+t) = 1(1+t)$ on $S^1$, degenerate monkey-saddle $x^3 - 3xy^2$ wall ($\det H = 0$, `6` alternating valleys vs `4`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BorsukUlamSpernerParityMathlib.lean`](lean/SheafHomologicalCoding/BorsukUlamSpernerParityMathlib.lean) + [`BorsukUlamSpernerParityStandalone.lean`](lean/SheafHomologicalCoding/BorsukUlamSpernerParityStandalone.lean) | 14 Mathlib4 / 18 Standalone | 2D Sperner's lemma exact door-counting parity (`N=6->11, 12->39, 24->143` ALL ODD) & 1D Borsuk–Ulam antipodal crossing (`crossings = 1` odd, odd-symm err `2.67e-15`), illegal-boundary (`0` rainbow triangles) & strictly positive even-function (`min = 1.0, 0` roots) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`ErdosKoRadoIntersectingMathlib.lean`](lean/SheafHomologicalCoding/ErdosKoRadoIntersectingMathlib.lean) + [`ErdosKoRadoIntersectingStandalone.lean`](lean/SheafHomologicalCoding/ErdosKoRadoIntersectingStandalone.lean) | 13 Mathlib4 / 17 Standalone | Erdős–Ko–Rado intersecting family ceiling at $n=8, k=3$ (star $\lvert S_0\rvert = 21$, `0/210` disjoint pairs, Katona cyclic slice `3 = k`) & Hilton–Milner non-trivial family (`|HM| = 16 < 21`, gap `5`), sub-critical $n=5 < 2k=6$ pigeonhole wall (`C(5,3) = 10 > C(4,2) = 6`, excess `+4`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`DilworthPosetAntichainMathlib.lean`](lean/SheafHomologicalCoding/DilworthPosetAntichainMathlib.lean) + [`DilworthPosetAntichainStandalone.lean`](lean/SheafHomologicalCoding/DilworthPosetAntichainStandalone.lean) | 10 Mathlib4 / 16 Standalone | Dilworth chain–antichain duality & Mirsky dual on Boolean poset $B_4$ (explicit 6-chain SCD covering `16/16` with `0` viols matching Sperner width `C(4,2) = 6` and height `5`), $N$-poset greedy chain-peeling wall (`3` chains vs exact Dilworth width `2`, `+50%` excess), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KruskalKatonaShadowMathlib.lean`](lean/SheafHomologicalCoding/KruskalKatonaShadowMathlib.lean) + [`KruskalKatonaShadowStandalone.lean`](lean/SheafHomologicalCoding/KruskalKatonaShadowStandalone.lean) | 14 Mathlib4 / 15 Standalone | Kruskal–Katona colexicographic $k$-uniform hypergraph shadow minimization ($k=3$: `m=4->6, 10->10, 13->13, 20->15`, `0/16` cascade viols), disjoint-triples shadow-explosion wall (`shadow = 12` vs Kruskal–Katona minimum `6`, `2.0x` blowup), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SzemerediRegularityGraphMathlib.lean`](lean/SheafHomologicalCoding/SzemerediRegularityGraphMathlib.lean) + [`SzemerediRegularityGraphStandalone.lean`](lean/SheafHomologicalCoding/SzemerediRegularityGraphStandalone.lean) | 11 Mathlib4 / 14 Standalone | Szemerédi regularity & Expander Mixing Lemma on Paley-17 tripartite blowup ($d=8/17$ err `0.000e0`, `408` triangles, `tri_gap = 0.0212`, `0/2000` EML viols, `max_disc = 0.0254`), Half-Graph $H_{16}$ irregularity wall (`wall_eps = 17/32 = 0.5313`, `wall_disc = 0.1172`, `4.61x` Paley), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KochenSpeckerContextualityMathlib.lean`](lean/SheafHomologicalCoding/KochenSpeckerContextualityMathlib.lean) + [`KochenSpeckerContextualityStandalone.lean`](lean/SheafHomologicalCoding/KochenSpeckerContextualityStandalone.lean) | 10 Mathlib4 / 15 Standalone | Peres–Mermin Kochen–Specker magic square quantum contextuality (`0.000e0` involution/commutation/row-col product err across 6 contexts), non-contextual hidden-variable wall (`0/512` classical $\pm 1$ assignments satisfy all 6 parity constraints; max `5/6`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KitaevToricCodeAnyonMathlib.lean`](lean/SheafHomologicalCoding/KitaevToricCodeAnyonMathlib.lean) + [`KitaevToricCodeAnyonStandalone.lean`](lean/SheafHomologicalCoding/KitaevToricCodeAnyonStandalone.lean) | 13 Mathlib4 / 15 Standalone | Kitaev toric code $\mathbb{Z}_2$ stabilizers on $3\times 3$ torus (`0/81` comm viols, `rX = rZ = 8`, `k = 2g = 2`, 4-fold degeneracy, exact Wilson loop anticommutation), genus-0 sphere cube wall ($\chi = 2 \implies k = 0$ unprotected ground state), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LovaszLocalLemmaSatMathlib.lean`](lean/SheafHomologicalCoding/LovaszLocalLemmaSatMathlib.lean) + [`LovaszLocalLemmaSatStandalone.lean`](lean/SheafHomologicalCoding/LovaszLocalLemmaSatStandalone.lean) | 10 Mathlib4 / 10 Standalone | Lovász Local Lemma & Moser–Tardos $4$-SAT resampling ($e p (d+1) = 0.5097 < 1$: `20/20` solved in avg `2.65` steps; exact $2^{10}$ audit `9/16 > 81/256`), super-critical complete $3$-SAT wall ($e p (d+1) = e = 2.7183 > 1$, `0/8` SAT), `10x10` + `8x8` + `6x6` SOS certs. |
| [`ErdosSzekeresMonotoneMathlib.lean`](lean/SheafHomologicalCoding/ErdosSzekeresMonotoneMathlib.lean) + [`ErdosSzekeresMonotoneStandalone.lean`](lean/SheafHomologicalCoding/ErdosSzekeresMonotoneStandalone.lean) | 11 Mathlib4 / 11 Standalone | Erdős–Szekeres monotone subsequence theorem & RSK Plancherel identity (`0/120` viols on $S_5$, `0/200` on $S_{10}$, exact $\sum (f^\lambda)^2 = 120$), sharp $n = r s = 9$ wall (`[3,2,1,6,5,4,9,8,7]` attains `LIS = 3, LDS = 3 < 4`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HasseBoundEllipticFpMathlib.lean`](lean/SheafHomologicalCoding/HasseBoundEllipticFpMathlib.lean) + [`HasseBoundEllipticFpStandalone.lean`](lean/SheafHomologicalCoding/HasseBoundEllipticFpStandalone.lean) | 12 Mathlib4 / 13 Standalone | Hasse–Weil elliptic-curve Frobenius trace bound $\lvert a_p\rvert \le 2\sqrt{p}$ across `23` primes (`0` Hasse & `0` supersingular $p \equiv 3 \pmod 4$ viols, `max_ratio = 0.9615`, `a_97 = 18`), genus-$2$ hyperelliptic curve wall over $\mathbb{F}_{17}$ (`35` pts, `trace = 17`, `2.0616x` past genus-$1$ Hasse), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PruferCayleyTreesMathlib.lean`](lean/SheafHomologicalCoding/PruferCayleyTreesMathlib.lean) + [`PruferCayleyTreesStandalone.lean`](lean/SheafHomologicalCoding/PruferCayleyTreesStandalone.lean) | 8 Mathlib4 / 11 Standalone | Cayley's formula $n^{n-2}$ & Prüfer sequence bijection ($n=5$: exhaustive `125/125` trees, `0` roundtrip & `0` degree viols; Kirchhoff $K_6$ `1,296` trees, `kirch_err = 1.09e-11`), disconnected $K_3 \sqcup K_3$ wall (Kirchhoff cofactor vanishes `0.000e0`, zero spanning trees), `10x10` + `8x8` + `6x6` SOS certs. |
| [`VanDerWaerdenApMathlib.lean`](lean/SheafHomologicalCoding/VanDerWaerdenApMathlib.lean) + [`VanDerWaerdenApStandalone.lean`](lean/SheafHomologicalCoding/VanDerWaerdenApStandalone.lean) | 9 Mathlib4 / 9 Standalone | Van der Waerden monochromatic arithmetic progressions (exhaustive $2^9 = 512$ certification of $W(2,3) = 9$: `0` AP-free colorings, mean `4.000000`, `avg_err = 0.000e0`, $r_3(9) = 5$), sharp $n = 8 = W(2,3) - 1$ boundary (`6` AP-free 2-colorings; `1744` 4-AP-free at $n=16$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SylowPSubgroupMathlib.lean`](lean/SheafHomologicalCoding/SylowPSubgroupMathlib.lean) + [`SylowPSubgroupStandalone.lean`](lean/SheafHomologicalCoding/SylowPSubgroupStandalone.lean) | 14 Mathlib4 / 14 Standalone | Sylow $p$-subgroup theorems on $S_4$ ($n_2 = 3, n_3 = 4$, transitive conjugation) and $A_5$ ($n_5 = 6, n_3 = 10$, element partition $1+15+20+24=60$), converse-of-Lagrange $A_4$ boundary (`0` order-6 subgroups across all $\binom{11}{5} = 462$ subsets), `10x10` + `8x8` + `6x6` SOS certs. |
| [`WedderburnArtinSimpleMathlib.lean`](lean/SheafHomologicalCoding/WedderburnArtinSimpleMathlib.lean) + [`WedderburnArtinSimpleStandalone.lean`](lean/SheafHomologicalCoding/WedderburnArtinSimpleStandalone.lean) | 11 Mathlib4 / 11 Standalone | Wedderburn–Artin semisimple ring decomposition on $\mathbb{R}[S_3] \cong \mathbb{R} \oplus \mathbb{R} \oplus M_2(\mathbb{R})$ (`idem_err = 1.11e-16`, `orth_err = 0.000e0`, `cent_err = 0.000e0`, `traces = [1, 1, 4]`), non-semisimple dual-number Jacobson radical boundary (`rad_norm = 1.0`, `rad_sq = 0.000e0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaloisCorrespondenceS3Mathlib.lean`](lean/SheafHomologicalCoding/GaloisCorrespondenceS3Mathlib.lean) + [`GaloisCorrespondenceS3Standalone.lean`](lean/SheafHomologicalCoding/GaloisCorrespondenceS3Standalone.lean) | 9 Mathlib4 / 10 Standalone | Galois fundamental theorem on $\mathbb{Q}(\sqrt[3]{2}, \omega)/\mathbb{Q}$ (exhaustive $S_3$ lattice: `6` subgroups, `3` normal vs `3` non-normal order-2; discriminant $\Delta = -108$ `disc_err = 2.84e-14`), non-normal cubic subfield boundary (`real_aut = 1 < 3`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GroebnerBuchbergerIdealMathlib.lean`](lean/SheafHomologicalCoding/GroebnerBuchbergerIdealMathlib.lean) + [`GroebnerBuchbergerIdealStandalone.lean`](lean/SheafHomologicalCoding/GroebnerBuchbergerIdealStandalone.lean) | 10 Mathlib4 / 9 Standalone | Buchberger's criterion and lexicographic Gröbner basis for the twisted cubic ideal (`gb_size = 4`, all `6/6` S-polynomials reduce to `0`), non-Gröbner raw generator boundary (`raw_rem_terms = 2` unreduced false negative for $y^3 - z^2 \in I$), `10x10` + `8x8` + `6x6` SOS certs. |

---

## Reproducing All Checks

```bash
cd sheaf-cohomology-and-homological-coding
./verify.sh
```

Or individually:
- **Standalone Zero-Mathlib Lean 4 modules (Lean 4.36+):**
```bash
lean lean/SheafHomologicalCoding/CellularSheafStandalone.lean
lean lean/SheafHomologicalCoding/HomologicalLdpcStandalone.lean
lean lean/SheafHomologicalCoding/HighDimExpandersStandalone.lean
lean lean/SheafHomologicalCoding/TamoBargLrcStandalone.lean
lean lean/SheafHomologicalCoding/HermitianAgCodesStandalone.lean
lean lean/SheafHomologicalCoding/MatroidHodgeStandalone.lean
lean lean/SheafHomologicalCoding/StabilizerCliffordQecStandalone.lean
lean lean/SheafHomologicalCoding/SymbolicRllEntropyStandalone.lean
lean lean/SheafHomologicalCoding/EllipticCurveHasseStandalone.lean
lean lean/SheafHomologicalCoding/RamanujanPaleyExpanderStandalone.lean
lean lean/SheafHomologicalCoding/ArikanPolarCodingStandalone.lean
lean lean/SheafHomologicalCoding/BchBerlekampMasseyStandalone.lean
lean lean/SheafHomologicalCoding/ShannonHuffmanKraftStandalone.lean
lean lean/SheafHomologicalCoding/CheegerIsoperimetricSpectralStandalone.lean
lean lean/SheafHomologicalCoding/ReedSolomonMdsStandalone.lean
lean lean/SheafHomologicalCoding/KirchhoffMatrixTreeStandalone.lean
lean lean/SheafHomologicalCoding/EulerPolyhedraGenusStandalone.lean
lean lean/SheafHomologicalCoding/GaloisFieldFftNttStandalone.lean
lean lean/SheafHomologicalCoding/BrouwerDegreeWindingStandalone.lean
lean lean/SheafHomologicalCoding/MinkowskiGeometryNumbersStandalone.lean
lean lean/SheafHomologicalCoding/GershgorinBirkhoffDoublyStochasticStandalone.lean
lean lean/SheafHomologicalCoding/SmithNormalFormTorsionStandalone.lean
lean lean/SheafHomologicalCoding/RiemannHurwitzBranchingStandalone.lean
lean lean/SheafHomologicalCoding/MinkowskiWeylPolytopeFarkasStandalone.lean
lean lean/SheafHomologicalCoding/DeRhamMayerVietorisCohomologyStandalone.lean
lean lean/SheafHomologicalCoding/TutteDeletionContractionMatroidStandalone.lean
lean lean/SheafHomologicalCoding/KunnethProductCohomologyStandalone.lean
lean lean/SheafHomologicalCoding/SimplicialCupProductCohomologyStandalone.lean
lean lean/SheafHomologicalCoding/MorseInequalitiesHandlebodyStandalone.lean
lean lean/SheafHomologicalCoding/BorsukUlamSpernerParityStandalone.lean
lean lean/SheafHomologicalCoding/ErdosKoRadoIntersectingStandalone.lean
lean lean/SheafHomologicalCoding/DilworthPosetAntichainStandalone.lean
lean lean/SheafHomologicalCoding/KruskalKatonaShadowStandalone.lean
lean lean/SheafHomologicalCoding/SzemerediRegularityGraphStandalone.lean
lean lean/SheafHomologicalCoding/KochenSpeckerContextualityStandalone.lean
lean lean/SheafHomologicalCoding/KitaevToricCodeAnyonStandalone.lean
lean lean/SheafHomologicalCoding/LovaszLocalLemmaSatStandalone.lean
lean lean/SheafHomologicalCoding/ErdosSzekeresMonotoneStandalone.lean
lean lean/SheafHomologicalCoding/HasseBoundEllipticFpStandalone.lean
lean lean/SheafHomologicalCoding/PruferCayleyTreesStandalone.lean
lean lean/SheafHomologicalCoding/VanDerWaerdenApStandalone.lean
lean lean/SheafHomologicalCoding/SylowPSubgroupStandalone.lean
lean lean/SheafHomologicalCoding/WedderburnArtinSimpleStandalone.lean
lean lean/SheafHomologicalCoding/GaloisCorrespondenceS3Standalone.lean
lean lean/SheafHomologicalCoding/GroebnerBuchbergerIdealStandalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Detailed Specifications

Full derivations, boundary analyses, and numerical verification tables are documented in [`docs/`](docs/).
