# Radon & Non-Euclidean Integral Geometry — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers spanning composite-modulus `ZMod(pq)` Radon-Mojette ghosts, 3D divisor-chain separation and blind Fritz John ultrahyperbolic self-healing, hyperbolic Poincaré $\mathbb{H}^2$ / Bruhat–Tits horocycle Radon transforms, ultrametric $p$-adic Vladimirov–Kozyrev & zero-mul tropical 26-DOP Radon envelopes, and parity-complete Funk–Radon + $SO(3)$ spherical-harmonic inversion.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 140 Lean 4 modules.
- **Clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or constructive).
- **Zero external Rust crates** in all 70 numerical verifiers.

---

## Directory Structure

```text
radon-integral-geometry/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated kernel, axiom, hygiene & Rust verifier
├── lean/
│   ├── RadonIntegralGeometry.lean
│   └── RadonIntegralGeometry/
│   │   ├── RadonMojetteMathlib.lean
│   │   ├── RadonMojetteStandalone.lean
│   │   ├── John3DRadonMathlib.lean
│   │   ├── John3DRadonStandalone.lean
│   │   ├── HyperbolicHorocycleMathlib.lean
│   │   ├── HyperbolicHorocycleStandalone.lean
│   │   ├── PadicTropicalRadonMathlib.lean
│   │   ├── PadicTropicalRadonStandalone.lean
│   │   ├── FunkRadonSphericalMathlib.lean
│   │   ├── FunkRadonSphericalStandalone.lean
│   │   ├── PadicHenselLiftingMathlib.lean
│   │   ├── PadicHenselLiftingStandalone.lean
│   │   ├── PellContinuedFractionMathlib.lean
│   │   ├── PellContinuedFractionStandalone.lean
│   │   ├── FermatWilsonTotientMathlib.lean
│   │   ├── FermatWilsonTotientStandalone.lean
│   │   ├── GaussQuadraticReciprocityMathlib.lean
│   │   ├── GaussQuadraticReciprocityStandalone.lean
│   │   ├── RadonProjectionSliceMathlib.lean
│   │   ├── RadonProjectionSliceStandalone.lean
│   │   ├── PoissonJacobiThetaMathlib.lean
│   │   ├── PoissonJacobiThetaStandalone.lean
│   │   ├── VandermondeLagrangeInterpMathlib.lean
│   │   ├── VandermondeLagrangeInterpStandalone.lean
│   │   ├── FrobeniusCoinChickenMcnuggetMathlib.lean
│   │   ├── FrobeniusCoinChickenMcnuggetStandalone.lean
│   │   ├── DirichletPigeonholeRamseyMathlib.lean
│   │   ├── DirichletPigeonholeRamseyStandalone.lean
│   │   ├── BuffonBarbierCroftonMathlib.lean
│   │   ├── BuffonBarbierCroftonStandalone.lean
│   │   ├── CayleyMengerPtolemyEdmMathlib.lean
│   │   ├── CayleyMengerPtolemyEdmStandalone.lean
│   │   ├── CaratheodoryHellyRadonConvexMathlib.lean
│   │   ├── CaratheodoryHellyRadonConvexStandalone.lean
│   │   ├── IsoperimetricWirtingerSteinerMathlib.lean
│   │   ├── IsoperimetricWirtingerSteinerStandalone.lean
│   │   ├── AbelRadonInversionMathlib.lean
│   │   ├── AbelRadonInversionStandalone.lean
│   │   ├── SantaloIntegralGeometryMathlib.lean
│   │   ├── SantaloIntegralGeometryStandalone.lean
│   │   ├── XrayHelgasonRangeMomentMathlib.lean
│   │   ├── XrayHelgasonRangeMomentStandalone.lean
│   │   ├── BrunnMinkowskiMixedVolumeMathlib.lean
│   │   ├── BrunnMinkowskiMixedVolumeStandalone.lean
│   │   ├── BesselHankelRadonTransformMathlib.lean
│   │   ├── BesselHankelRadonTransformStandalone.lean
│   │   ├── SteinerParallelOffsetFormulaMathlib.lean
│   │   ├── SteinerParallelOffsetFormulaStandalone.lean
│   │   ├── CavalieriArchimedesSliceMathlib.lean
│   │   ├── CavalieriArchimedesSliceStandalone.lean
│   │   ├── BlaschkeSelectionHausdorffMetricMathlib.lean
│   │   ├── BlaschkeSelectionHausdorffMetricStandalone.lean
│   │   ├── MellinTransformParsevalMathlib.lean
│   │   ├── MellinTransformParsevalStandalone.lean
│   │   ├── BrascampLiebLoomisWhitneyMathlib.lean
│   │   ├── BrascampLiebLoomisWhitneyStandalone.lean
│   │   ├── PrekopaLeindlerLogConcaveMathlib.lean
│   │   ├── PrekopaLeindlerLogConcaveStandalone.lean
│   │   ├── TverbergRadonPartitionMathlib.lean
│   │   ├── TverbergRadonPartitionStandalone.lean
│   │   ├── DvoretzkySphericalSectionMathlib.lean
│   │   ├── DvoretzkySphericalSectionStandalone.lean
│   │   ├── HamburgerMomentHankelMathlib.lean
│   │   ├── HamburgerMomentHankelStandalone.lean
│   │   ├── SelbergTraceLaplacianMathlib.lean
│   │   ├── SelbergTraceLaplacianStandalone.lean
│   │   ├── FubiniStudyProjectiveGeomMathlib.lean
│   │   ├── FubiniStudyProjectiveGeomStandalone.lean
│   │   ├── BerryPhaseGeometricHolonomyMathlib.lean
│   │   ├── BerryPhaseGeometricHolonomyStandalone.lean
│   │   ├── BunimovichStadiumErgodicMathlib.lean
│   │   ├── BunimovichStadiumErgodicStandalone.lean
│   │   ├── SzemerediTrotterIncidenceMathlib.lean
│   │   ├── SzemerediTrotterIncidenceStandalone.lean
│   │   ├── DedekindEtaModularMathlib.lean
│   │   ├── DedekindEtaModularStandalone.lean
│   │   ├── RamanujanTauCongMathlib.lean
│   │   ├── RamanujanTauCongStandalone.lean
│   │   ├── RiemannRochGraphMathlib.lean
│   │   ├── RiemannRochGraphStandalone.lean
│   │   ├── EisensteinModularFormMathlib.lean
│   │   ├── EisensteinModularFormStandalone.lean
│   │   ├── EllipticGroupLawMathlib.lean
│   │   ├── EllipticGroupLawStandalone.lean
│   │   ├── DirichletPrimesMod4Mathlib.lean
│   │   ├── DirichletPrimesMod4Standalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`radon_integral_geometry_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── radon_mojette_verifier.rs
│   │       ├── john_3d_radon_verifier.rs
│   │       ├── hyperbolic_horocycle_verifier.rs
│   │       ├── padic_tropical_radon_verifier.rs
│   │       ├── funk_radon_sh_verifier.rs
│   │       ├── padic_hensel_lifting_verifier.rs
│   │       ├── pell_continued_fraction_verifier.rs
│   │       ├── fermat_wilson_totient_verifier.rs
│   │       ├── gauss_quadratic_reciprocity_verifier.rs
│   │       ├── radon_projection_slice_verifier.rs
│   │       ├── poisson_jacobi_theta_verifier.rs
│   │       ├── vandermonde_lagrange_interp_verifier.rs
│   │       ├── frobenius_coin_mcnugget_verifier.rs
│   │       ├── dirichlet_pigeonhole_verifier.rs
│   │       ├── buffon_barbier_crofton_verifier.rs
│   │       ├── cayley_menger_ptolemy_edm_verifier.rs
│   │       ├── caratheodory_helly_radon_convex_verifier.rs
│   │       ├── isoperimetric_wirtinger_steiner_verifier.rs
│   │       ├── abel_radon_inversion_verifier.rs
│   │       ├── santalo_integral_geometry_verifier.rs
│   │       ├── xray_helgason_range_moment_verifier.rs
│   │       ├── brunn_minkowski_mixed_vol_verifier.rs
│   │       ├── bessel_hankel_radon_verifier.rs
│   │       ├── steiner_parallel_offset_verifier.rs
│   │       ├── cavalieri_archimedes_slice_verifier.rs
│   │       ├── hausdorff_blaschke_metric_verifier.rs
│   │       ├── mellin_transform_parseval_verifier.rs
│   │       ├── brascamp_lieb_loomis_verifier.rs
│   │       ├── prekopa_leindler_logconcave_verifier.rs
│   │       ├── tverberg_radon_partition_verifier.rs
│   │       ├── dvoretzky_spherical_section_verifier.rs
│   │       ├── hamburger_moment_hankel_verifier.rs
│   │       ├── selberg_trace_laplacian_verifier.rs
│   │       ├── fubini_study_projective_geom_verifier.rs
│   │       ├── berry_phase_holonomy_verifier.rs
│   │       ├── bunimovich_stadium_ergodic_verifier.rs
│   │       ├── szemeredi_trotter_incidence_verifier.rs
│   │       ├── dedekind_eta_modular_verifier.rs
│   │       ├── ramanujan_tau_cong_verifier.rs
│   │       ├── riemann_roch_graph_verifier.rs
│   │       ├── eisenstein_modular_form_verifier.rs
│   │       ├── elliptic_group_law_verifier.rs
│   │       ├── dirichlet_primes_mod4_verifier.rs
│   └── results/
│   │       ├── radon_mojette_audit.json
│   │       ├── john_3d_radon_audit.json
│   │       ├── hyperbolic_horocycle_audit.json
│   │       ├── padic_tropical_radon_audit.json
│   │       ├── funk_radon_sh_audit.json
│   │       ├── padic_hensel_lifting_audit.json
│   │       ├── pell_continued_fraction_audit.json
│   │       ├── fermat_wilson_totient_audit.json
│   │       ├── gauss_quadratic_reciprocity_audit.json
│   │       ├── radon_projection_slice_audit.json
│   │       ├── poisson_jacobi_theta_audit.json
│   │       ├── vandermonde_lagrange_interp_audit.json
│   │       ├── frobenius_coin_mcnugget_audit.json
│   │       ├── dirichlet_pigeonhole_audit.json
│   │       ├── buffon_barbier_crofton_audit.json
│   │       ├── cayley_menger_ptolemy_edm_audit.json
│   │       ├── caratheodory_helly_radon_convex_audit.json
│   │       ├── isoperimetric_wirtinger_steiner_audit.json
│   │       ├── abel_radon_inversion_audit.json
│   │       ├── santalo_integral_geometry_audit.json
│   │       ├── xray_helgason_range_moment_audit.json
│   │       ├── brunn_minkowski_mixed_vol_audit.json
│   │       ├── bessel_hankel_radon_audit.json
│   │       ├── steiner_parallel_offset_audit.json
│   │       ├── cavalieri_archimedes_slice_audit.json
│   │       ├── hausdorff_blaschke_metric_audit.json
│   │       ├── mellin_transform_parseval_audit.json
│   │       ├── brascamp_lieb_loomis_audit.json
│   │       ├── prekopa_leindler_logconcave_audit.json
│   │       ├── tverberg_radon_partition_audit.json
│   │       ├── dvoretzky_spherical_section_audit.json
│   │       ├── hamburger_moment_hankel_audit.json
│   │       ├── selberg_trace_laplacian_audit.json
│   │       ├── fubini_study_projective_geom_audit.json
│   │       ├── berry_phase_holonomy_audit.json
│   │       ├── bunimovich_stadium_ergodic_audit.json
│   │       ├── szemeredi_trotter_incidence_audit.json
│   │       ├── dedekind_eta_modular_audit.json
│   │       ├── ramanujan_tau_cong_audit.json
│   │       ├── riemann_roch_graph_audit.json
│   │       ├── eisenstein_modular_form_audit.json
│   │       ├── elliptic_group_law_audit.json
│   │       ├── dirichlet_primes_mod4_audit.json
└── docs/
│   ├── RADON_MOJETTE_RIDGELET_SPEC.md
│   ├── JOHN_3D_RADON_MULTIFRONT_SPEC.md
│   ├── HYPERBOLIC_HOROCYCLE_RADON_SPEC.md
│   ├── PADIC_TROPICAL_RADON_SPEC.md
│   ├── FUNK_RADON_SPHERICAL_SH_SPEC.md
│   ├── PADIC_HENSEL_LIFTING_SPEC.md
│   ├── PELL_CONTINUED_FRACTION_SPEC.md
│   ├── FERMAT_WILSON_TOTIENT_SPEC.md
│   ├── GAUSS_QUADRATIC_RECIPROCITY_SPEC.md
│   ├── RADON_PROJECTION_SLICE_SPEC.md
│   ├── POISSON_JACOBI_THETA_SPEC.md
│   ├── VANDERMONDE_LAGRANGE_INTERP_SPEC.md
│   ├── FROBENIUS_COIN_MCNUGGET_SPEC.md
│   ├── DIRICHLET_PIGEONHOLE_SPEC.md
│   ├── BUFFON_BARBIER_CROFTON_SPEC.md
│   ├── CAYLEY_MENGER_PTOLEMY_EDM_SPEC.md
│   ├── CARATHEODORY_HELLY_RADON_CONVEX_SPEC.md
│   ├── ISOPERIMETRIC_WIRTINGER_STEINER_SPEC.md
│   ├── ABEL_RADON_INVERSION_SPEC.md
│   ├── SANTALO_INTEGRAL_GEOMETRY_SPEC.md
│   ├── XRAY_HELGASON_RANGE_MOMENT_SPEC.md
│   ├── BRUNN_MINKOWSKI_MIXED_VOLUME_SPEC.md
│   ├── BESSEL_HANKEL_RADON_TRANSFORM_SPEC.md
│   ├── STEINER_PARALLEL_OFFSET_FORMULA_SPEC.md
│   ├── CAVALIERI_ARCHIMEDES_SLICE_SPEC.md
│   ├── BLASCHKE_SELECTION_HAUSDORFF_METRIC_SPEC.md
│   ├── MELLIN_TRANSFORM_PARSEVAL_SPEC.md
│   ├── BRASCAMP_LIEB_LOOMIS_WHITNEY_SPEC.md
│   ├── PREKOPA_LEINDLER_LOGCONCAVE_SPEC.md
│   ├── TVERBERG_RADON_PARTITION_SPEC.md
│   ├── DVORETZKY_SPHERICAL_SECTION_SPEC.md
│   ├── HAMBURGER_MOMENT_HANKEL_SPEC.md
│   ├── SELBERG_TRACE_LAPLACIAN_SPEC.md
│   ├── FUBINI_STUDY_PROJECTIVE_GEOM_SPEC.md
│   ├── BERRY_PHASE_GEOMETRIC_HOLONOMY_SPEC.md
│   ├── BUNIMOVICH_STADIUM_ERGODIC_SPEC.md
│   ├── SZEMEREDI_TROTTER_INCIDENCE_SPEC.md
│   ├── DEDEKIND_ETA_MODULAR_SPEC.md
│   ├── RAMANUJAN_TAU_CONG_SPEC.md
│   ├── RIEMANN_ROCH_GRAPH_SPEC.md
│   ├── EISENSTEIN_MODULAR_FORM_SPEC.md
│   ├── ELLIPTIC_GROUP_LAW_SPEC.md
│   ├── DIRICHLET_PRIMES_MOD4_SPEC.md
```

---

## Formal Lean 4 Modules (469 Mathlib4 + 574 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Scope & Numerical Verification |
| :--- | :--- | :--- |
| [`RadonMojetteMathlib.lean`](lean/RadonIntegralGeometry/RadonMojetteMathlib.lean) + [`RadonMojetteStandalone.lean`](lean/RadonIntegralGeometry/RadonMojetteStandalone.lean) | 21 Mathlib4 / 21 Standalone | Composite `ZMod(pq)` CRT ghost nullity `(p-1)(q-1)(p+q)`, projective completion (), warped unit-Jacobian Mojette-Ridgelet (`+21.57 dB` vs 2D Haar at `185x`), `99.00 dB` erasure recovery after `22.2%` packet loss, `8x8` + `6x6` SOS certs. |
| [`John3DRadonMathlib.lean`](lean/RadonIntegralGeometry/John3DRadonMathlib.lean) + [`John3DRadonStandalone.lean`](lean/RadonIntegralGeometry/John3DRadonStandalone.lean) | 19 Mathlib4 / 20 Standalone | 3D `ZMod(N)^3` divisor-chain separation (0 X-ray ghosts iff `Omega(N) <= 2`), blind zero-parity Fritz John ultrahyperbolic self-healing ( `+9.01 dB`), `+18.29 dB` vs 3D Haar at `204.8x`, `+15.00 dB` on crossing X-junctions, `10x10` + `8x8` SOS certs. |
| [`HyperbolicHorocycleMathlib.lean`](lean/RadonIntegralGeometry/HyperbolicHorocycleMathlib.lean) + [`HyperbolicHorocycleStandalone.lean`](lean/RadonIntegralGeometry/HyperbolicHorocycleStandalone.lean) | 19 Mathlib4 / 19 Standalone | Poincaré $\mathbb{H}^2$ Helgason–Horocycle Radon (`+23.57 dB` / `227x` lower MSE vs 2D Haar at `204.8x`), Bruhat–Tits tree horocycle intertwining (`4.44e-16`, `+19.42 dB` on 2,047-node tree), Ramanujan, `10x10` + `8x8` SOS certs. |
| [`PadicTropicalRadonMathlib.lean`](lean/RadonIntegralGeometry/PadicTropicalRadonMathlib.lean) + [`PadicTropicalRadonStandalone.lean`](lean/RadonIntegralGeometry/PadicTropicalRadonStandalone.lean) | 18 Mathlib4 / 20 Standalone | Ultrametric $p$-adic Vladimirov–Kozyrev exact diagonalization (`6.28e-16` off-diag, `+51.19 dB` 2-adic / `+61.50 dB` 3-adic vs DCT), zero-mul tropical max-plus 26-DOP hulls (`28.57x` tighter than AABB, `96.5%` false-ray rejection), `10x10` + `8x8` SOS certs. |
| [`FunkRadonSphericalMathlib.lean`](lean/RadonIntegralGeometry/FunkRadonSphericalMathlib.lean) + [`FunkRadonSphericalStandalone.lean`](lean/RadonIntegralGeometry/FunkRadonSphericalStandalone.lean) | 20 Mathlib4 / 20 Standalone | Parity-complete Funk+Hemisphere & Lambertian+Hemisphere deconvolution (`+156.99 dB` noiseless / `+13.75 dB` noisy), exact `SO(3)` Wigner-D equivariance (`9.00e-16`), `+36.29 dB` global / `+31.77 dB` polar over Lat-Long DCT, `10x10` + `8x8` SOS certs. |
| [`PadicHenselLiftingMathlib.lean`](lean/RadonIntegralGeometry/PadicHenselLiftingMathlib.lean) + [`PadicHenselLiftingStandalone.lean`](lean/RadonIntegralGeometry/PadicHenselLiftingStandalone.lean) | 13 Mathlib4 / 20 Standalone | p-adic Hensel's Lemma & 3-step quadratic Newton lifting to $p^8$ precision ($\sqrt{2} \in \mathbb{Z}_7$ mod $7^8 = 5{,}764{,}801$ & $\sqrt{-1} \in \mathbb{Z}_5$ mod $5^8 = 390{,}625$ exact), `0/1,024` 7-adic ultrametric/isosceles violations, non-residue walls ($\sqrt{3} \notin \mathbb{Z}_7$, $\sqrt{2} \notin \mathbb{Z}_5$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PellContinuedFractionMathlib.lean`](lean/RadonIntegralGeometry/PellContinuedFractionMathlib.lean) + [`PellContinuedFractionStandalone.lean`](lean/RadonIntegralGeometry/PellContinuedFractionStandalone.lean) | 14 Mathlib4 / 17 Standalone | Periodic continued fractions & Pell's equation $x^2 - D y^2 = 1$: exact Bhaskara/Fermat $D = 61$ fundamental solution $(1766319049, 226153980)$ in `i128` (`res = 1`), Hurwitz sharp constant $1/\sqrt{5}$, perfect-square $D = 9$ & mod-3 $x^2 - 3y^2 = -1$ obstruction walls (`0/10,000`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`FermatWilsonTotientMathlib.lean`](lean/RadonIntegralGeometry/FermatWilsonTotientMathlib.lean) + [`FermatWilsonTotientStandalone.lean`](lean/RadonIntegralGeometry/FermatWilsonTotientStandalone.lean) | 15 Mathlib4 / 18 Standalone | Gauss divisor totient sum (`0/2,000` viol), Wilson primality iff (`0/199` viol across 46 primes), exhaustive `3,233/3,233` RSA-3233 roundtrip (`0` viol), Carmichael `561 = 3*11*17` Fermat-liar wall (`320/320` fool Fermat, immediately caught by Miller–Rabin `67^2 == 1 mod 561`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaussQuadraticReciprocityMathlib.lean`](lean/RadonIntegralGeometry/GaussQuadraticReciprocityMathlib.lean) + [`GaussQuadraticReciprocityStandalone.lean`](lean/RadonIntegralGeometry/GaussQuadraticReciprocityStandalone.lean) | 15 Mathlib4 / 18 Standalone | Exhaustive Gauss Quadratic Reciprocity across ALL `990` distinct odd prime pairs `< 200` (`0` QR, `0` 1st-Supp, `0` 2nd-Supp viol), $\mathbb{F}_{101}$ exact `50/50` QR/QNR partition & `0/10,000` multiplicativity viol, composite Jacobi `(2/15) = +1` trap (`0` roots of $x^2 \equiv 2 \pmod{15}$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`RadonProjectionSliceMathlib.lean`](lean/RadonIntegralGeometry/RadonProjectionSliceMathlib.lean) + [`RadonProjectionSliceStandalone.lean`](lean/RadonIntegralGeometry/RadonProjectionSliceStandalone.lean) | 11 Mathlib4 / 15 Standalone | 2D Radon Fourier Projection-Slice theorem (`128` angle-frequency checks: max err `5.329e-15`; Helgason mass err `6.217e-15`), $60^\circ$ limited-angle missing-wedge blind-spot wall (`33.33%` Fourier wedge: ghost mode `k = (0, 6)` has `2.030e-9` captured energy, `99.999999%` invisible), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PoissonJacobiThetaMathlib.lean`](lean/RadonIntegralGeometry/PoissonJacobiThetaMathlib.lean) + [`PoissonJacobiThetaStandalone.lean`](lean/RadonIntegralGeometry/PoissonJacobiThetaStandalone.lean) | 7 Mathlib4 / 9 Standalone | Poisson summation & Jacobi theta modular inversion ($\theta(t) = t^{-1/2}\theta(1/t)$ across `10` scales: max rel err `2.809e-16`, $\theta(1) = 1.086435$), Lorentzian tail-truncation wall (10-term dual Poisson err `8.882e-16` outperforms 100-term naive sum err `0.019900` by `2.24e13x` with `10x` fewer terms), `10x10` + `8x8` + `6x6` SOS certs. |
| [`VandermondeLagrangeInterpMathlib.lean`](lean/RadonIntegralGeometry/VandermondeLagrangeInterpMathlib.lean) + [`VandermondeLagrangeInterpStandalone.lean`](lean/RadonIntegralGeometry/VandermondeLagrangeInterpStandalone.lean) | 8 Mathlib4 / 11 Standalone | Vandermonde determinant product (`det = 68.872594`, rel err `3.508e-15`), Lagrange partition of unity (`1.776e-15`) & degree-5 exact recovery (`1.421e-14`), coalescing duplicate-node singularity (`det_dup = 0.000e0`) & 12-node equispaced conditioning explosion ($\kappa_\infty(V_{12}) = 3.174 \times 10^9$) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`FrobeniusCoinChickenMcnuggetMathlib.lean`](lean/RadonIntegralGeometry/FrobeniusCoinChickenMcnuggetMathlib.lean) + [`FrobeniusCoinChickenMcnuggetStandalone.lean`](lean/RadonIntegralGeometry/FrobeniusCoinChickenMcnuggetStandalone.lean) | 12 Mathlib4 / 18 Standalone | Sylvester two-coin Frobenius number $g(a,b) = ab - a - b$, exact non-representable count $(a-1)(b-1)/2$, Chicken McNugget triple $g(6,9,20) = 43$ & exact DP reachability certification, non-coprime $\gcd(a,b) > 1$ infinite-gap wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`DirichletPigeonholeRamseyMathlib.lean`](lean/RadonIntegralGeometry/DirichletPigeonholeRamseyMathlib.lean) + [`DirichletPigeonholeRamseyStandalone.lean`](lean/RadonIntegralGeometry/DirichletPigeonholeRamseyStandalone.lean) | 4 Mathlib4 / 11 Standalone | Dirichlet pigeonhole Diophantine approximation (`0/12` viol, `max_ratio = 0.939946`), Zu Chongzhi $355/113$ (`2.668e-7`) & Fibonacci Cassini $610/377$ locking onto Hurwitz $1/\sqrt{5}$, golden-ratio badly approximable wall (`min_phi_all = 0.381966`, `3.820e11x` stronger than Liouville), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BuffonBarbierCroftonMathlib.lean`](lean/RadonIntegralGeometry/BuffonBarbierCroftonMathlib.lean) + [`BuffonBarbierCroftonStandalone.lean`](lean/RadonIntegralGeometry/BuffonBarbierCroftonStandalone.lean) | 5 Mathlib4 / 7 Standalone | Cauchy–Crofton support-width perimeter integration, Barbier constant-width theorem on Reuleaux triangle ($w = 1$, width dev `1.523e-8`, Barbier err `3.589e-8`) & Blaschke–Lebesgue area minimization (gap `0.080627` below disk), non-convex Greek-cross hull wall (`deficit = 2.343146`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`CayleyMengerPtolemyEdmMathlib.lean`](lean/RadonIntegralGeometry/CayleyMengerPtolemyEdmMathlib.lean) + [`CayleyMengerPtolemyEdmStandalone.lean`](lean/RadonIntegralGeometry/CayleyMengerPtolemyEdmStandalone.lean) | 12 Mathlib4 / 15 Standalone | Cayley–Menger Euclidean distance matrix determinant (3-4-5 right triangle $\det = -576$, exact Heron area $6$, equilateral tetrahedron volume), Ptolemy cyclic quadrilateral equality on $3 \times 4$ rectangle vs strict non-cyclic kite gap (`36`), non-Euclidean $(1,1,3)$ triangle-violation wall ($\det = +45 > 0$, negative area$^2$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`CaratheodoryHellyRadonConvexMathlib.lean`](lean/RadonIntegralGeometry/CaratheodoryHellyRadonConvexMathlib.lean) + [`CaratheodoryHellyRadonConvexStandalone.lean`](lean/RadonIntegralGeometry/CaratheodoryHellyRadonConvexStandalone.lean) | 14 Mathlib4 / 12 Standalone | Combinatorial convexity trio in $\mathbb{R}^2$: Radon 4-point partition (`err = 0.000e0`), Carathéodory 3-vertex 12-gon recovery (`err = 0.000e0`) & Helly 4-halfplane intersection, Helly pairwise-only sharpness wall ($3/3$ pairs intersect yet global $\min \sum d_i^2 = 1.0 > 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`IsoperimetricWirtingerSteinerMathlib.lean`](lean/RadonIntegralGeometry/IsoperimetricWirtingerSteinerMathlib.lean) + [`IsoperimetricWirtingerSteinerStandalone.lean`](lean/RadonIntegralGeometry/IsoperimetricWirtingerSteinerStandalone.lean) | 8 Mathlib4 / 10 Standalone | Planar isoperimetric inequality $L^2 - 4\pi A \ge 0$, Bonnesen annular strengthening (square margin `3.010290`), regular $n$-gon monotonicity $Q_3 \uparrow Q_{1024} = 0.999997$ & Steiner symmetrization perimeter drop (`2.485281`), $100 \times 1$ needle (`Q = 0.0308`, deficit `39,547.36`) & figure-8 signed-area (`err = 2.0`) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`AbelRadonInversionMathlib.lean`](lean/RadonIntegralGeometry/AbelRadonInversionMathlib.lean) + [`AbelRadonInversionStandalone.lean`](lean/RadonIntegralGeometry/AbelRadonInversionStandalone.lean) | 9 Mathlib4 / 10 Standalone | Exact circular Abel–Radon transform & inversion ($f_1 = 1 - \rho^2$, $f_2 = (1 - \rho^2)^2$, forward/inverse err $\le 1.11\text{e-}15$), Volterra semigroup $A^2[f_1] = \frac{\pi}{2}(1-r^2)^2$ (`6.66e-16`) & mass conservation (`6.66e-16`), Hadamard $H^{1/2}$ high-frequency noise wall (`14.54x` half-deriv & `400x` full-deriv amplification), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SantaloIntegralGeometryMathlib.lean`](lean/RadonIntegralGeometry/SantaloIntegralGeometryMathlib.lean) + [`SantaloIntegralGeometryStandalone.lean`](lean/RadonIntegralGeometry/SantaloIntegralGeometryStandalone.lean) | 7 Mathlib4 / 11 Standalone | Blaschke–Santaló inequality & Mahler volume product ($M(Q^2) = 8 < M(H_6) = 9 < M(B_2^2) = \pi^2$, bipolar & $SL(2,\mathbb{R})$ invariance err `0.000e0`, 3D gap `6.879`), un-centered shift $c = (0.9, 0)$ blowup wall ($M = 800/19 = 4.266\pi^2$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`XrayHelgasonRangeMomentMathlib.lean`](lean/RadonIntegralGeometry/XrayHelgasonRangeMomentMathlib.lean) + [`XrayHelgasonRangeMomentStandalone.lean`](lean/RadonIntegralGeometry/XrayHelgasonRangeMomentStandalone.lean) | 7 Mathlib4 / 12 Standalone | Helgason–Ludwig 2D Radon range moment consistency ($m_0, m_1, m_2$ err $\le 1.78\text{e-}15$, exact 7-24-25 $m_2$ harmonic $1/8$, forbidden $\lvert n\rvert>k$ harmonics `4.41e-16`), inconsistent gain-drift sinogram wall ($n=3$ harmonic `0.25` in $m_0$, outside $\mathrm{Range}(R)$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BrunnMinkowskiMixedVolumeMathlib.lean`](lean/RadonIntegralGeometry/BrunnMinkowskiMixedVolumeMathlib.lean) + [`BrunnMinkowskiMixedVolumeStandalone.lean`](lean/RadonIntegralGeometry/BrunnMinkowskiMixedVolumeStandalone.lean) | 12 Mathlib4 / 14 Standalone | Brunn–Minkowski $1/d$-root volume concavity (`0` viols, midpoint surplus `0.500000`, 3D surplus `0.725681`) & Alexandrov–Fenchel mixed area ($V = 17/2$, gap $225/4$, homothetic gap `0.000e0`), un-rooted volume concavity boundary counterexample ($A(\text{mid}) = 4 < 5$, deficit `-1.0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BesselHankelRadonTransformMathlib.lean`](lean/RadonIntegralGeometry/BesselHankelRadonTransformMathlib.lean) + [`BesselHankelRadonTransformStandalone.lean`](lean/RadonIntegralGeometry/BesselHankelRadonTransformStandalone.lean) | 6 Mathlib4 / 8 Standalone | 2D radial Hankel–Bessel transform Gaussian self-duality (`4.44e-15`), Laguerre–Gaussian mode (`1.11e-15`) & 2D Hankel–Plancherel energy conservation (`1.78e-15`), unweighted 1D cosine transform Jacobian-drop wall ($\sqrt{2\pi}$ vs $2\pi$ at $k=0$, `60.11%` error), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SteinerParallelOffsetFormulaMathlib.lean`](lean/RadonIntegralGeometry/SteinerParallelOffsetFormulaMathlib.lean) + [`SteinerParallelOffsetFormulaStandalone.lean`](lean/RadonIntegralGeometry/SteinerParallelOffsetFormulaStandalone.lean) | 12 Mathlib4 / 13 Standalone | Steiner parallel-body Minkowski polynomial in 2D ($4 \times 3$ rect, $A'=L$ err `3.68e-9`, $d^2A = 2\pi$ err `0.000e0`) & 3D ($2 \times 3 \times 4$ box decomp err `0.000e0`), inward erosion beyond inradius ($r=-3$ phantom area `8.274 > 0`) & reflex L-shape (`deficit = 1 - pi/4 = 0.2146`) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`CavalieriArchimedesSliceMathlib.lean`](lean/RadonIntegralGeometry/CavalieriArchimedesSliceMathlib.lean) + [`CavalieriArchimedesSliceStandalone.lean`](lean/RadonIntegralGeometry/CavalieriArchimedesSliceStandalone.lean) | 9 Mathlib4 / 11 Standalone | Cavalieri–Archimedes cylinder–hemisphere–cone slice identity ($2/3$ ratio err `6.66e-16`) & Steinmetz bicylinder volume $16/3$ (`err = 0.000e0`), sheared-cube ($s=3$) surface-area fallacy wall (volume invariant `1.0`, lateral area jumps `2.081x` to $2 + 2\sqrt{10}$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BlaschkeSelectionHausdorffMetricMathlib.lean`](lean/RadonIntegralGeometry/BlaschkeSelectionHausdorffMetricMathlib.lean) + [`BlaschkeSelectionHausdorffMetricStandalone.lean`](lean/RadonIntegralGeometry/BlaschkeSelectionHausdorffMetricStandalone.lean) | 8 Mathlib4 / 18 Standalone | Hausdorff metric & support-function $L^\infty$ isometry ($d_H(B_2^2, Q^2) = \sqrt{2}-1$ err `0.000e0`, inscribed $P_n$ quadratic $O(n^{-2})$ rate err `2.22e-16`, `250.23x` ratio, triangle slack `0.048`), directed-Hausdorff asymmetry (`gap = 1.0`) & staircase-perimeter non-convergence (`d_H = 3.54e-4` yet `+41.421%` arc excess) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`MellinTransformParsevalMathlib.lean`](lean/RadonIntegralGeometry/MellinTransformParsevalMathlib.lean) + [`MellinTransformParsevalStandalone.lean`](lean/RadonIntegralGeometry/MellinTransformParsevalStandalone.lean) | 7 Mathlib4 / 16 Standalone | Mellin integral transform $\mathcal{M}[e^{-x}](s) = \Gamma(s)$ (`max_err = 6.66e-16`), multiplicative scale invariance ($a=3, s=2 \implies 1/9$, err `4.16e-17`) & Mellin–Plancherel Parseval isometry at $c=1$ (`1/4` err `1.25e-15`), strip-of-holomorphicity pole blowup wall at $s=0$ (`13.24 -> 27.05`, exact $6\ln 10$ growth), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BrascampLiebLoomisWhitneyMathlib.lean`](lean/RadonIntegralGeometry/BrascampLiebLoomisWhitneyMathlib.lean) + [`BrascampLiebLoomisWhitneyStandalone.lean`](lean/RadonIntegralGeometry/BrascampLiebLoomisWhitneyStandalone.lean) | 11 Mathlib4 / 13 Standalone | Loomis–Whitney 3D projection volume inequality (`box ratio = 1.000`, ball $16/(9\pi) = 0.5659$ err `1.11e-16`, octahedron $2/9$ err `0.000e0`) & exact Gaussian Brascamp–Lieb equality ($\pi^{3/2}$ err `7.11e-15`), missing-projection unbounded cylinder wall ($L=1000 \implies \mathrm{Vol}^2/A_{xy}^2 = 10^6$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PrekopaLeindlerLogConcaveMathlib.lean`](lean/RadonIntegralGeometry/PrekopaLeindlerLogConcaveMathlib.lean) + [`PrekopaLeindlerLogConcaveStandalone.lean`](lean/RadonIntegralGeometry/PrekopaLeindlerLogConcaveStandalone.lean) | 8 Mathlib4 / 15 Standalone | Prékopa–Leindler functional Brunn–Minkowski inequality on Gaussians ($\sigma_1=1, \sigma_2=3 \implies I_h/\mathrm{RHS} = \sqrt{5/3}$ err `6.66e-16`; equal-variance saturation $\sqrt{8\pi}$ err `7.11e-15`), bimodal non-log-concave violation wall ($m(0) = 0.0111 \ll 0.500$, `45.01x` failure), `10x10` + `8x8` + `6x6` SOS certs. |
| [`TverbergRadonPartitionMathlib.lean`](lean/RadonIntegralGeometry/TverbergRadonPartitionMathlib.lean) + [`TverbergRadonPartitionStandalone.lean`](lean/RadonIntegralGeometry/TverbergRadonPartitionStandalone.lean) | 12 Mathlib4 / 16 Standalone | Tverberg–Radon convex hull partition ($d=2, r=3 \implies N=7$: hexagon+interior `err = 4.48e-16`, regular heptagon `err = 8.33e-16`, Radon square `err = 0.000e0`), sharp $N=6$ generic convex hexagon boundary counterexample (exhaustive check across all $S(6,3)=90$ 3-partitions yields `min_margin = 0.0269 > 0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`DvoretzkySphericalSectionMathlib.lean`](lean/RadonIntegralGeometry/DvoretzkySphericalSectionMathlib.lean) + [`DvoretzkySphericalSectionStandalone.lean`](lean/RadonIntegralGeometry/DvoretzkySphericalSectionStandalone.lean) | 7 Mathlib4 / 10 Standalone | Dvoretzky almost-Euclidean 2D section $E_2 \subset \ell_1^{16}$ (exact Banach–Mazur distortion $1/\cos(\pi/32) = 1.004839$ err `4.44e-16`, `orth_err = 2.22e-16`, `3.98x` compression from ambient $\sqrt{16}=4.0$), coordinate-plane $\operatorname{span}(e_1,e_2)$ wall ($\sqrt{2} = 1.4142$, `85.61x` larger deviation from Euclidean), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HamburgerMomentHankelMathlib.lean`](lean/RadonIntegralGeometry/HamburgerMomentHankelMathlib.lean) + [`HamburgerMomentHankelStandalone.lean`](lean/RadonIntegralGeometry/HamburgerMomentHankelStandalone.lean) | 12 Mathlib4 / 16 Standalone | Hamburger & Stieltjes moment Hankel positivity (Gaussian $\det H_0..H_4 = [1,1,2,12,288]$ err `0.000e0`, Stieltjes exponential $\det H_0..H_3 = [1,1,4,144]$ err `0.000e0`), sub-unit kurtosis boundary counterexample (`[1,0,1,0,0.5]` gives $\det H_2 = -0.5$ & witness $c^\top H_2 c = -0.5 < 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SelbergTraceLaplacianMathlib.lean`](lean/RadonIntegralGeometry/SelbergTraceLaplacianMathlib.lean) + [`SelbergTraceLaplacianStandalone.lean`](lean/RadonIntegralGeometry/SelbergTraceLaplacianStandalone.lean) | 6 Mathlib4 / 9 Standalone | Poisson–Selberg heat trace duality & Jacobi modular inversion across 6 scales (`geo_m0_err = 0.000e0`, exact Weyl asymptotic matching), UV spectral truncation wall at $t = 10^{-4}$ (`62.49%` shortfall, `wall_uv_err = 17.629`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`FubiniStudyProjectiveGeomMathlib.lean`](lean/RadonIntegralGeometry/FubiniStudyProjectiveGeomMathlib.lean) + [`FubiniStudyProjectiveGeomStandalone.lean`](lean/RadonIntegralGeometry/FubiniStudyProjectiveGeomStandalone.lean) | 13 Mathlib4 / 9 Standalone | Fubini–Study projective geometry on $\mathbb{CP}^1 \cong S^2$ (`gauge_err = 3.89e-16`, `u_err = 3.89e-16`, Hopf isometry `5.55e-17`, Bargmann octant `0.000e0`, Wirtinger vol $\pi$ err `1.06e-13`), dual chordal gauge (`2.0000`) & $SL(2,\mathbb{C})$ boost (`0.7357` rad) walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`BerryPhaseGeometricHolonomyMathlib.lean`](lean/RadonIntegralGeometry/BerryPhaseGeometricHolonomyMathlib.lean) + [`BerryPhaseGeometricHolonomyStandalone.lean`](lean/RadonIntegralGeometry/BerryPhaseGeometricHolonomyStandalone.lean) | 11 Mathlib4 / 12 Standalone | Berry geometric phase & Pancharatnam–Bargmann holonomy ($\theta \in \lbrace\pi/3,\pi/2,2\pi/3\rbrace$: `max_berry_err = 2.31e-7`, exact $U(1)$ gauge invariance `3.11e-15`, adiabatic RK4 survival `0.99999968`), conical $B=0$ monopole crossing wall (`wall_p_cross = 3.75e-33`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BunimovichStadiumErgodicMathlib.lean`](lean/RadonIntegralGeometry/BunimovichStadiumErgodicMathlib.lean) + [`BunimovichStadiumErgodicStandalone.lean`](lean/RadonIntegralGeometry/BunimovichStadiumErgodicStandalone.lean) | 7 Mathlib4 / 8 Standalone | Bunimovich stadium defocusing billiard chaos ($25$ bounces: specular isometry `1.11e-15`, `6,595,371x` separation amplification), integrable circle $L=0$ wall (exact angular momentum drift `3.89e-16`, `22.30x` shear, `295,771x` quieter), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SzemerediTrotterIncidenceMathlib.lean`](lean/RadonIntegralGeometry/SzemerediTrotterIncidenceMathlib.lean) + [`SzemerediTrotterIncidenceStandalone.lean`](lean/RadonIntegralGeometry/SzemerediTrotterIncidenceStandalone.lean) | 7 Mathlib4 / 9 Standalone | Szemerédi–Trotter real point–line incidence bound $I(P,L) = O(n^{2/3}m^{2/3}+n+m)$ on integer grids (`ratios = [0.6478, 0.6669, 0.6768]`, `max_real = 0.6768`), finite-field $PG(2,\mathbb{F}_q)$ projective plane wall (`PG(2,7)`: `57` points, `456` incidences, $O(n^{3/2})$ ratios `[2.079, 4.688, 10.037]`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`DedekindEtaModularMathlib.lean`](lean/RadonIntegralGeometry/DedekindEtaModularMathlib.lean) + [`DedekindEtaModularStandalone.lean`](lean/RadonIntegralGeometry/DedekindEtaModularStandalone.lean) | 8 Mathlib4 / 10 Standalone | Dedekind $\eta(i/y) = \sqrt{y}\,\eta(iy)$ modular $S$-inversion (`mod_err = 5.301e-16`), weight-$12$ $\Delta(i/y) = y^{12}\Delta(iy)$ (`delta_err = 9.231e-15`) & Euler pentagonal theorem (`pent_err = 0.000e0`), missing $q^{1/24}$ Casimir anomaly wall at $y=3$ ($wall_ratio = e^{2\pi/9} = 2.009994$, `wall_err = 0.000e0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`RamanujanTauCongMathlib.lean`](lean/RadonIntegralGeometry/RamanujanTauCongMathlib.lean) + [`RamanujanTauCongStandalone.lean`](lean/RadonIntegralGeometry/RamanujanTauCongStandalone.lean) | 13 Mathlib4 / 12 Standalone | Ramanujan discriminant cusp form $\Delta(q) = \sum \tau(n) q^n$ (`109` coprime multiplicativity checks, `7` Hecke prime-power recurrences, `36/36` mod-$691$ congruences, `11/11` Deligne bounds `max_ratio = 0.5898`), non-cusp $\Delta(q) + q^2$ boundary counterexample (`mult_err = 252`, `cong_err = 1`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`RiemannRochGraphMathlib.lean`](lean/RadonIntegralGeometry/RiemannRochGraphMathlib.lean) + [`RiemannRochGraphStandalone.lean`](lean/RadonIntegralGeometry/RiemannRochGraphStandalone.lean) | 11 Mathlib4 / 11 Standalone | Baker–Norine discrete Riemann–Roch theorem on finite graphs ($K_4$ genus $g=3$, `18` divisors with `0` duality violations, $r(K)=2$; $C_5$ genus $g=1$, `8` divisors with `0` violations), sharp sub-genus $\deg(D) = g - 1$ unwinning divisor boundary (`r(D) = r(K-D) = -1`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`EisensteinModularFormMathlib.lean`](lean/RadonIntegralGeometry/EisensteinModularFormMathlib.lean) + [`EisensteinModularFormStandalone.lean`](lean/RadonIntegralGeometry/EisensteinModularFormStandalone.lean) | 11 Mathlib4 / 10 Standalone | Eisenstein modular forms $E_4, E_6$, weight-$12$ discriminant identity $E_4^3 - E_6^2 = 1728\Delta$ (`0` violations through $q^{16}$, $j$-constant `744`, $S$-inversion `e4_err = 6.88e-16`, `e6_err = 8.13e-16`, `e6(i) = 3.36e-16`), quasi-modular $E_2$ anomaly boundary (`anom_err = 8.88e-16`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`EllipticGroupLawMathlib.lean`](lean/RadonIntegralGeometry/EllipticGroupLawMathlib.lean) + [`EllipticGroupLawStandalone.lean`](lean/RadonIntegralGeometry/EllipticGroupLawStandalone.lean) | 10 Mathlib4 / 10 Standalone | Elliptic curve chord-and-tangent group law on $E(\mathbb{F}_{11}) : y^2 = x^3 - x + 1$ (`order = 10`, Frobenius trace $a_{11} = 2$, discriminant core `23`, exhaustive abelian group axioms across all `1,000` triples with `0` comm/assoc violations), singular nodal cubic boundary (`grad = (0, 0)`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`DirichletPrimesMod4Mathlib.lean`](lean/RadonIntegralGeometry/DirichletPrimesMod4Mathlib.lean) + [`DirichletPrimesMod4Standalone.lean`](lean/RadonIntegralGeometry/DirichletPrimesMod4Standalone.lean) | 10 Mathlib4 / 10 Standalone | Dirichlet's theorem on primes mod $4$ and $L(1, \chi_4) = \pi/4$ (`l1_err = 2.22e-16`; prime counts up to `100,000`: $\pi(N;4,1) = 4783$, $\pi(N;4,3) = 4808$, ratio `0.994800`), non-coprime $2 \pmod 4$ boundary (`1` prime total, `0` in $0 \pmod 4$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`NonAbelianAttenuatedRadonMathlib.lean`](lean/RadonIntegralGeometry/NonAbelianAttenuatedRadonMathlib.lean) + [`NonAbelianAttenuatedRadonStandalone.lean`](lean/RadonIntegralGeometry/NonAbelianAttenuatedRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Non-Abelian $SU(2)$ attenuated tensor Radon transform, gauge-potential kernel annihilation, Pestov curvature energy, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`SymplecticMetaplecticMoyalRadonMathlib.lean`](lean/RadonIntegralGeometry/SymplecticMetaplecticMoyalRadonMathlib.lean) + [`SymplecticMetaplecticMoyalRadonStandalone.lean`](lean/RadonIntegralGeometry/SymplecticMetaplecticMoyalRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Symplectic–metaplectic Moyal–Wigner phase-space Radon transform, Heisenberg–Weyl exact inversion, Fock-1 Wigner negativity wall, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`GrassmannianSiegelBuildingRadonMathlib.lean`](lean/RadonIntegralGeometry/GrassmannianSiegelBuildingRadonMathlib.lean) + [`GrassmannianSiegelBuildingRadonStandalone.lean`](lean/RadonIntegralGeometry/GrassmannianSiegelBuildingRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Grassmannian $\mathrm{Gr}(2,4)$ Plücker, Siegel upper half-space $\mathbb{H}_2$, and $\tilde{A}_2$ Bruhat–Tits building Hecke Radon transforms, plus $10\times 10$ + $8\times 8$ SOS certs. |
| [`GeodesicBoundaryRigidityFinslerRadonMathlib.lean`](lean/RadonIntegralGeometry/GeodesicBoundaryRigidityFinslerRadonMathlib.lean) + [`GeodesicBoundaryRigidityFinslerRadonStandalone.lean`](lean/RadonIntegralGeometry/GeodesicBoundaryRigidityFinslerRadonStandalone.lean) | 17 Mathlib4 / 17 Standalone | Geodesic boundary-rigidity, Pestov identity, and anisotropic Finsler-metric Radon transforms with focal-caustic walls, plus $10\times 10$ + $8\times 8$ SOS certs. |
| [`QuaternionicOctonionicCliffordRadonMathlib.lean`](lean/RadonIntegralGeometry/QuaternionicOctonionicCliffordRadonMathlib.lean) + [`QuaternionicOctonionicCliffordRadonStandalone.lean`](lean/RadonIntegralGeometry/QuaternionicOctonionicCliffordRadonStandalone.lean) | 17 Mathlib4 / 17 Standalone | Quaternionic, octonionic (Degen 8-square & Moufang), and Clifford-algebraic Radon transforms with non-associativity obstruction wall, plus $10\times 10$ + $8\times 8$ SOS certs. |
| [`QuantumQJacksonBerkovichRadonMathlib.lean`](lean/RadonIntegralGeometry/QuantumQJacksonBerkovichRadonMathlib.lean) + [`QuantumQJacksonBerkovichRadonStandalone.lean`](lean/RadonIntegralGeometry/QuantumQJacksonBerkovichRadonStandalone.lean) | 16 Mathlib4 / 17 Standalone | Quantum $q$-Jackson difference calculus, Berkovich non-Archimedean analytic tree Radon transforms, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`VLineComptonConeBeamRadonMathlib.lean`](lean/RadonIntegralGeometry/VLineComptonConeBeamRadonMathlib.lean) + [`VLineComptonConeBeamRadonStandalone.lean`](lean/RadonIntegralGeometry/VLineComptonConeBeamRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | V-line broken-ray, Compton scatter, and cone-beam tomographic Radon transforms with Tuy completeness conditions, plus $10\times 10$ + $8\times 8$ SOS certs. |
| [`QuantumChannelCPTPRadonMathlib.lean`](lean/RadonIntegralGeometry/QuantumChannelCPTPRadonMathlib.lean) + [`QuantumChannelCPTPRadonStandalone.lean`](lean/RadonIntegralGeometry/QuantumChannelCPTPRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Quantum channel CPTP process tomography, Choi–Jamiołkowski positivity vs. transpose non-CP obstruction wall, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`ArithmeticFqKloostermanAdelicRadonMathlib.lean`](lean/RadonIntegralGeometry/ArithmeticFqKloostermanAdelicRadonMathlib.lean) + [`ArithmeticFqKloostermanAdelicRadonStandalone.lean`](lean/RadonIntegralGeometry/ArithmeticFqKloostermanAdelicRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Finite-field $\mathbb{PG}(2,\mathbb{F}_q)$ projective Radon inversion, Kloosterman–Weil exponential-sum bounds, and adelic Radon transforms, plus $10\times 10$ + $8\times 8$ SOS certs. |
| [`SphericalMeanDarbouxHuygensRadonMathlib.lean`](lean/RadonIntegralGeometry/SphericalMeanDarbouxHuygensRadonMathlib.lean) + [`SphericalMeanDarbouxHuygensRadonStandalone.lean`](lean/RadonIntegralGeometry/SphericalMeanDarbouxHuygensRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Spherical-mean Radon transform, 3D Darboux–EPD wave equation, Huygens sharp-propagation principle vs. 2D wake wall, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`SubRiemannianHeisenbergCarnotRadonMathlib.lean`](lean/RadonIntegralGeometry/SubRiemannianHeisenbergCarnotRadonMathlib.lean) + [`SubRiemannianHeisenbergCarnotRadonStandalone.lean`](lean/RadonIntegralGeometry/SubRiemannianHeisenbergCarnotRadonStandalone.lean) | 18 Mathlib4 / 17 Standalone | Sub-Riemannian Heisenberg–Carnot group Radon transform, Kohn sub-Laplacian Folland fundamental solution, Korányi gauge, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`TopologicalEulerPHTECTRadonMathlib.lean`](lean/RadonIntegralGeometry/TopologicalEulerPHTECTRadonMathlib.lean) + [`TopologicalEulerPHTECTRadonStandalone.lean`](lean/RadonIntegralGeometry/TopologicalEulerPHTECTRadonStandalone.lean) | 18 Mathlib4 / 17 Standalone | Topological Euler characteristic (ECT) and Persistent Homology Transform (PHT) Radon injectivity, Morse filtration walls, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`FreeProbGaussianSliceMPRadonMathlib.lean`](lean/RadonIntegralGeometry/FreeProbGaussianSliceMPRadonMathlib.lean) + [`FreeProbGaussianSliceMPRadonStandalone.lean`](lean/RadonIntegralGeometry/FreeProbGaussianSliceMPRadonStandalone.lean) | 18 Mathlib4 / 17 Standalone | High-dimensional Gaussian-slice, Voiculescu free-probability $R$-transform, Wigner Catalan moments, and Marchenko–Pastur Radon transforms, plus $10\times 10$ + $8\times 8$ SOS certs. |
| [`ComplexCPnCauchyFantappieRadonMathlib.lean`](lean/RadonIntegralGeometry/ComplexCPnCauchyFantappieRadonMathlib.lean) + [`ComplexCPnCauchyFantappieRadonStandalone.lean`](lean/RadonIntegralGeometry/ComplexCPnCauchyFantappieRadonStandalone.lean) | 17 Mathlib4 / 17 Standalone | Complex projective $\mathbb{CP}^n$ Radon transform, Cauchy–Fantappiè integral kernels, Bergman/Szegő boundary blowup walls, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`SlicedWassersteinMongeAmpereRadonMathlib.lean`](lean/RadonIntegralGeometry/SlicedWassersteinMongeAmpereRadonMathlib.lean) + [`SlicedWassersteinMongeAmpereRadonStandalone.lean`](lean/RadonIntegralGeometry/SlicedWassersteinMongeAmpereRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Sliced-Wasserstein optimal transport Radon distance, 1D Brenier monotone rearrangement, Monge–Ampère convexity, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`LightconeVlasovBoltzmannRadonMathlib.lean`](lean/RadonIntegralGeometry/LightconeVlasovBoltzmannRadonMathlib.lean) + [`LightconeVlasovBoltzmannRadonStandalone.lean`](lean/RadonIntegralGeometry/LightconeVlasovBoltzmannRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Relativistic lightcone Radon transform, Boltzmann $H$-theorem entropy monotonicity, and Vlasov–Poisson plasma Penrose-stability walls, plus $10\times 10$ + $8\times 8$ SOS certs. |
| [`NeuralBarronRidgeRNormRadonMathlib.lean`](lean/RadonIntegralGeometry/NeuralBarronRidgeRNormRadonMathlib.lean) + [`NeuralBarronRidgeRNormRadonStandalone.lean`](lean/RadonIntegralGeometry/NeuralBarronRidgeRNormRadonStandalone.lean) | 16 Mathlib4 / 17 Standalone | Neural-Barron function space, ridge-function decompositions, Radon Total-Variation ($\mathcal{R}$-norm) bounds, and parity-curse walls, plus $10\times 10$ + $8\times 8$ SOS certs. |
| [`HolographicHKLLKinematicCroftonRadonMathlib.lean`](lean/RadonIntegralGeometry/HolographicHKLLKinematicCroftonRadonMathlib.lean) + [`HolographicHKLLKinematicCroftonRadonStandalone.lean`](lean/RadonIntegralGeometry/HolographicHKLLKinematicCroftonRadonStandalone.lean) | 18 Mathlib4 / 17 Standalone | AdS$_3$/CFT$_2$ HKLL geodesic Radon transform, kinematic-space $\mathrm{dS}_2$ Crofton entanglement density, Ryu–Takayanagi SSA, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`ExpanderPaleyCheegerRadonMathlib.lean`](lean/RadonIntegralGeometry/ExpanderPaleyCheegerRadonMathlib.lean) + [`ExpanderPaleyCheegerRadonStandalone.lean`](lean/RadonIntegralGeometry/ExpanderPaleyCheegerRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Cayley expander & Paley graph $P_{13}$ discrete Radon inversion, Alon–Milman Cheeger bounds, Expander Mixing Lemma, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`FractionalRieszCaffarelliSilvestreRadonMathlib.lean`](lean/RadonIntegralGeometry/FractionalRieszCaffarelliSilvestreRadonMathlib.lean) + [`FractionalRieszCaffarelliSilvestreRadonStandalone.lean`](lean/RadonIntegralGeometry/FractionalRieszCaffarelliSilvestreRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Fractional Laplacian $(-\Delta)^s$, Riesz-potential Radon intertwining, Caffarelli–Silvestre half-space harmonic extension, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`KakeyaDvirXRayMaximalRadonMathlib.lean`](lean/RadonIntegralGeometry/KakeyaDvirXRayMaximalRadonMathlib.lean) + [`KakeyaDvirXRayMaximalRadonStandalone.lean`](lean/RadonIntegralGeometry/KakeyaDvirXRayMaximalRadonStandalone.lean) | 17 Mathlib4 / 17 Standalone | Finite-field $\mathbb{F}_q^n$ Dvir polynomial-method Kakeya bounds, sharp Faber $\mathbb{F}_q^2$ constructions, Wolff hairbrush X-ray estimates, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`MagneticThermostatAnosovPestovRadonMathlib.lean`](lean/RadonIntegralGeometry/MagneticThermostatAnosovPestovRadonMathlib.lean) + [`MagneticThermostatAnosovPestovRadonStandalone.lean`](lean/RadonIntegralGeometry/MagneticThermostatAnosovPestovRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Magnetic-geodesic, Gaussian-thermostat, and Anosov-flow Pestov attenuated tensor Radon transforms with Lorentz orthogonality and $10\times 10$ + $8\times 8$ SOS certs. |
| [`GelfandGraevKappaHarishChandraRadonMathlib.lean`](lean/RadonIntegralGeometry/GelfandGraevKappaHarishChandraRadonMathlib.lean) + [`GelfandGraevKappaHarishChandraRadonStandalone.lean`](lean/RadonIntegralGeometry/GelfandGraevKappaHarishChandraRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Gelfand–Graev–Shapiro $\kappa$-operator, $SL(2,\mathbb{C})$ horospherical Radon transform, $\mathbb{H}^3$ Harish-Chandra Plancherel inversion, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`CompressedSensingRIPJLChaosRadonMathlib.lean`](lean/RadonIntegralGeometry/CompressedSensingRIPJLChaosRadonMathlib.lean) + [`CompressedSensingRIPJLChaosRadonStandalone.lean`](lean/RadonIntegralGeometry/CompressedSensingRIPJLChaosRadonStandalone.lean) | 18 Mathlib4 / 17 Standalone | Compressed-sensing Restricted Isometry Property (RIP), Welch coherence bounds, Wiener–Hermite polynomial chaos orthogonality, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`BrokenRayBilliardReflectionRadonMathlib.lean`](lean/RadonIntegralGeometry/BrokenRayBilliardReflectionRadonMathlib.lean) + [`BrokenRayBilliardReflectionRadonStandalone.lean`](lean/RadonIntegralGeometry/BrokenRayBilliardReflectionRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Broken-ray and specular billiard-reflection Radon transforms, Householder isometry, mirror-unfolding odd-kernel cancellation walls, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`SymmetricConeGindikinWishartRadonMathlib.lean`](lean/RadonIntegralGeometry/SymmetricConeGindikinWishartRadonMathlib.lean) + [`SymmetricConeGindikinWishartRadonStandalone.lean`](lean/RadonIntegralGeometry/SymmetricConeGindikinWishartRadonStandalone.lean) | 17 Mathlib4 / 17 Standalone | Symmetric-space positive-definite cone $\mathrm{Sym}^+_n(\mathbb{R})$ matrix Radon, Cholesky/Cayley contraction, Wishart Vandermonde repulsion, and $10\times 10$ + $8\times 8$ SOS certs. |
| [`MojetteKatzEhrhartPolytopalRadonMathlib.lean`](lean/RadonIntegralGeometry/MojetteKatzEhrhartPolytopalRadonMathlib.lean) + [`MojetteKatzEhrhartPolytopalRadonStandalone.lean`](lean/RadonIntegralGeometry/MojetteKatzEhrhartPolytopalRadonStandalone.lean) | 19 Mathlib4 / 17 Standalone | Discrete Mojette Radon transform, Katz exact-reconstruction criterion, ghost-kernel walls, Pick's theorem, Ehrhart reciprocity, and $10\times 10$ + $8\times 8$ SOS certs. |

---

## Reproducing All Checks

```bash
cd radon-integral-geometry
./verify.sh
```

Or individually:
- **Standalone Zero-Mathlib Lean 4 modules (Lean 4.36+):**
```bash
lean lean/RadonIntegralGeometry/RadonMojetteStandalone.lean
lean lean/RadonIntegralGeometry/John3DRadonStandalone.lean
lean lean/RadonIntegralGeometry/HyperbolicHorocycleStandalone.lean
lean lean/RadonIntegralGeometry/PadicTropicalRadonStandalone.lean
lean lean/RadonIntegralGeometry/FunkRadonSphericalStandalone.lean
lean lean/RadonIntegralGeometry/PadicHenselLiftingStandalone.lean
lean lean/RadonIntegralGeometry/PellContinuedFractionStandalone.lean
lean lean/RadonIntegralGeometry/FermatWilsonTotientStandalone.lean
lean lean/RadonIntegralGeometry/GaussQuadraticReciprocityStandalone.lean
lean lean/RadonIntegralGeometry/RadonProjectionSliceStandalone.lean
lean lean/RadonIntegralGeometry/PoissonJacobiThetaStandalone.lean
lean lean/RadonIntegralGeometry/VandermondeLagrangeInterpStandalone.lean
lean lean/RadonIntegralGeometry/FrobeniusCoinChickenMcnuggetStandalone.lean
lean lean/RadonIntegralGeometry/DirichletPigeonholeRamseyStandalone.lean
lean lean/RadonIntegralGeometry/BuffonBarbierCroftonStandalone.lean
lean lean/RadonIntegralGeometry/CayleyMengerPtolemyEdmStandalone.lean
lean lean/RadonIntegralGeometry/CaratheodoryHellyRadonConvexStandalone.lean
lean lean/RadonIntegralGeometry/IsoperimetricWirtingerSteinerStandalone.lean
lean lean/RadonIntegralGeometry/AbelRadonInversionStandalone.lean
lean lean/RadonIntegralGeometry/SantaloIntegralGeometryStandalone.lean
lean lean/RadonIntegralGeometry/XrayHelgasonRangeMomentStandalone.lean
lean lean/RadonIntegralGeometry/BrunnMinkowskiMixedVolumeStandalone.lean
lean lean/RadonIntegralGeometry/BesselHankelRadonTransformStandalone.lean
lean lean/RadonIntegralGeometry/SteinerParallelOffsetFormulaStandalone.lean
lean lean/RadonIntegralGeometry/CavalieriArchimedesSliceStandalone.lean
lean lean/RadonIntegralGeometry/BlaschkeSelectionHausdorffMetricStandalone.lean
lean lean/RadonIntegralGeometry/MellinTransformParsevalStandalone.lean
lean lean/RadonIntegralGeometry/BrascampLiebLoomisWhitneyStandalone.lean
lean lean/RadonIntegralGeometry/PrekopaLeindlerLogConcaveStandalone.lean
lean lean/RadonIntegralGeometry/TverbergRadonPartitionStandalone.lean
lean lean/RadonIntegralGeometry/DvoretzkySphericalSectionStandalone.lean
lean lean/RadonIntegralGeometry/HamburgerMomentHankelStandalone.lean
lean lean/RadonIntegralGeometry/SelbergTraceLaplacianStandalone.lean
lean lean/RadonIntegralGeometry/FubiniStudyProjectiveGeomStandalone.lean
lean lean/RadonIntegralGeometry/BerryPhaseGeometricHolonomyStandalone.lean
lean lean/RadonIntegralGeometry/BunimovichStadiumErgodicStandalone.lean
lean lean/RadonIntegralGeometry/SzemerediTrotterIncidenceStandalone.lean
lean lean/RadonIntegralGeometry/DedekindEtaModularStandalone.lean
lean lean/RadonIntegralGeometry/RamanujanTauCongStandalone.lean
lean lean/RadonIntegralGeometry/RiemannRochGraphStandalone.lean
lean lean/RadonIntegralGeometry/EisensteinModularFormStandalone.lean
lean lean/RadonIntegralGeometry/EllipticGroupLawStandalone.lean
lean lean/RadonIntegralGeometry/DirichletPrimesMod4Standalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Detailed Specifications

Full derivations, boundary analyses, and numerical verification tables are documented in [`docs/`](docs/).
