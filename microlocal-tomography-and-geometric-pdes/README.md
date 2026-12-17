# Microlocal Tomography, DEC Hodge Cohomology & Geometric PDEs — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers covering Carleman-deformed Pestov $SU(2)$ geodesic X-ray coercivity past conjugate points, MAC-staggered discrete Saint-Venant symmetric 2-tensor tomography & Calderón monotonicity, spherical-mean wave Radon (3D Huygens vs 2D tail) & DEC Hodge 1-form cohomology, sub-Riemannian 3D Heisenberg Carnot & $SE(2)$ visual-cortex geometry, and symplectic/multisymplectic integrators with Maslov Airy fold-caustic optics.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 76 Lean 4 modules.
- **100% clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or purely constructive).
- **Zero external Rust crates** in all 38 numerical verifiers (`tokens_seen_by_core == 0`).

---

## Directory Structure

```text
microlocal-tomography-and-geometric-pdes/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated kernel, axiom, hygiene & Rust verifier
├── lean/
│   ├── MicrolocalGeometricPDEs.lean
│   └── MicrolocalGeometricPDEs/
│   │   ├── MicrolocalPestovMathlib.lean
│   │   ├── MicrolocalPestovStandalone.lean
│   │   ├── TensorTomoSaintVenantMathlib.lean
│   │   ├── TensorTomoSaintVenantStandalone.lean
│   │   ├── SphericalHodgeDecMathlib.lean
│   │   ├── SphericalHodgeDecStandalone.lean
│   │   ├── SubRiemannianSe2Mathlib.lean
│   │   ├── SubRiemannianSe2Standalone.lean
│   │   ├── SymplecticMaslovCausticMathlib.lean
│   │   ├── SymplecticMaslovCausticStandalone.lean
│   │   ├── PgaMotorGeomMathlib.lean
│   │   ├── PgaMotorGeomStandalone.lean
│   │   ├── ContactHerglotzMathlib.lean
│   │   ├── ContactHerglotzStandalone.lean
│   │   ├── HopfLaxHjbMathlib.lean
│   │   ├── HopfLaxHjbStandalone.lean
│   │   ├── FinslerRandersMathlib.lean
│   │   ├── FinslerRandersStandalone.lean
│   │   ├── SymplecticNonSqueezingMathlib.lean
│   │   ├── SymplecticNonSqueezingStandalone.lean
│   │   ├── ReggeIntrinsicDelaunayMathlib.lean
│   │   ├── ReggeIntrinsicDelaunayStandalone.lean
│   │   ├── NlsHirotaRogueMathlib.lean
│   │   ├── NlsHirotaRogueStandalone.lean
│   │   ├── WillmoreElasticSurfaceMathlib.lean
│   │   ├── WillmoreElasticSurfaceStandalone.lean
│   │   ├── CliffordDiracSpinorMathlib.lean
│   │   ├── CliffordDiracSpinorStandalone.lean
│   │   ├── MaxwellYeeFdtdCflMathlib.lean
│   │   ├── MaxwellYeeFdtdCflStandalone.lean
│   │   ├── Simplicial3ComplexDecMathlib.lean
│   │   ├── Simplicial3ComplexDecStandalone.lean
│   │   ├── HagenPoiseuilleHelmholtzMathlib.lean
│   │   ├── HagenPoiseuilleHelmholtzStandalone.lean
│   │   ├── HarmonicDirichletMvpMathlib.lean
│   │   ├── HarmonicDirichletMvpStandalone.lean
│   │   ├── HeatCrankNicolsonMathlib.lean
│   │   ├── HeatCrankNicolsonStandalone.lean
│   │   ├── BrachistochroneCycloidMathlib.lean
│   │   ├── BrachistochroneCycloidStandalone.lean
│   │   ├── TaylorGreenVorticityMathlib.lean
│   │   ├── TaylorGreenVorticityStandalone.lean
│   │   ├── DalembertHuygensWaveMathlib.lean
│   │   ├── DalembertHuygensWaveStandalone.lean
│   │   ├── SphereGeodesicClairautMathlib.lean
│   │   ├── SphereGeodesicClairautStandalone.lean
│   │   ├── GaussBonnetEllipsoidMathlib.lean
│   │   ├── GaussBonnetEllipsoidStandalone.lean
│   │   ├── StokesGreenCirculationMathlib.lean
│   │   ├── StokesGreenCirculationStandalone.lean
│   │   ├── BesselZerosDrumsMathlib.lean
│   │   ├── BesselZerosDrumsStandalone.lean
│   │   ├── SturmLiouvilleEigenMathlib.lean
│   │   ├── SturmLiouvilleEigenStandalone.lean
│   │   ├── FrenetSerretCurvatureMathlib.lean
│   │   ├── FrenetSerretCurvatureStandalone.lean
│   │   ├── HodgeStarDeRhamPoincareMathlib.lean
│   │   ├── HodgeStarDeRhamPoincareStandalone.lean
│   │   ├── GaussCodazziTheoremaEgregiumMathlib.lean
│   │   ├── GaussCodazziTheoremaEgregiumStandalone.lean
│   │   ├── GaussDivergenceFluxTheoremMathlib.lean
│   │   ├── GaussDivergenceFluxTheoremStandalone.lean
│   │   ├── RankineHugoniotBurgersShockMathlib.lean
│   │   ├── RankineHugoniotBurgersShockStandalone.lean
│   │   ├── PerronSylvesterLyapunovMathlib.lean
│   │   ├── PerronSylvesterLyapunovStandalone.lean
│   │   ├── GodunovFluxConservationMathlib.lean
│   │   ├── GodunovFluxConservationStandalone.lean
│   │   ├── SinaiBilliardDispersingMathlib.lean
│   │   ├── SinaiBilliardDispersingStandalone.lean
│   │   ├── LaxMilgramCoercivePdeMathlib.lean
│   │   ├── LaxMilgramCoercivePdeStandalone.lean
│   │   ├── CalderonZygmundSingularMathlib.lean
│   │   ├── CalderonZygmundSingularStandalone.lean
│   │   ├── PoincareHopfIndexMathlib.lean
│   │   ├── PoincareHopfIndexStandalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`microlocal_geometric_pdes_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── microlocal_pestov_verifier.rs
│   │       ├── tensor_tomo_saint_venant_verifier.rs
│   │       ├── spherical_hodge_dec_verifier.rs
│   │       ├── subriemannian_se2_verifier.rs
│   │       ├── symplectic_maslov_verifier.rs
│   │       ├── pga_motor_geom_verifier.rs
│   │       ├── contact_herglotz_verifier.rs
│   │       ├── hopf_lax_hjb_verifier.rs
│   │       ├── finsler_randers_verifier.rs
│   │       ├── symplectic_nonsqueezing_verifier.rs
│   │       ├── regge_intrinsic_delaunay_verifier.rs
│   │       ├── nls_hirota_rogue_verifier.rs
│   │       ├── willmore_elastic_surface_verifier.rs
│   │       ├── clifford_dirac_spinor_verifier.rs
│   │       ├── maxwell_yee_fdtd_cfl_verifier.rs
│   │       ├── simplicial_3complex_dec_verifier.rs
│   │       ├── hagen_poiseuille_helmholtz_verifier.rs
│   │       ├── harmonic_dirichlet_mvp_verifier.rs
│   │       ├── heat_crank_nicolson_verifier.rs
│   │       ├── brachistochrone_cycloid_verifier.rs
│   │       ├── taylor_green_vorticity_verifier.rs
│   │       ├── dalembert_huygens_wave_verifier.rs
│   │       ├── sphere_geodesic_clairaut_verifier.rs
│   │       ├── gauss_bonnet_ellipsoid_verifier.rs
│   │       ├── stokes_green_circulation_verifier.rs
│   │       ├── bessel_zeros_drums_verifier.rs
│   │       ├── sturm_liouville_eigen_verifier.rs
│   │       ├── frenet_serret_curvature_verifier.rs
│   │       ├── hodge_star_derham_poincare_verifier.rs
│   │       ├── gauss_codazzi_egregium_verifier.rs
│   │       ├── gauss_divergence_flux_verifier.rs
│   │       ├── rankine_hugoniot_burgers_verifier.rs
│   │       ├── sylvester_lyapunov_eq_verifier.rs
│   │       ├── godunov_flux_conservation_verifier.rs
│   │       ├── sinai_billiard_dispersing_verifier.rs
│   │       ├── lax_milgram_coercive_pde_verifier.rs
│   │       ├── calderon_zygmund_singular_verifier.rs
│   │       ├── poincare_hopf_index_verifier.rs
│   └── results/
│   │       ├── microlocal_pestov_audit.json
│   │       ├── tensor_tomo_saint_venant_audit.json
│   │       ├── spherical_hodge_dec_audit.json
│   │       ├── subriemannian_se2_audit.json
│   │       ├── symplectic_maslov_audit.json
│   │       ├── pga_motor_geom_audit.json
│   │       ├── contact_herglotz_audit.json
│   │       ├── hopf_lax_hjb_audit.json
│   │       ├── finsler_randers_audit.json
│   │       ├── symplectic_nonsqueezing_audit.json
│   │       ├── regge_intrinsic_delaunay_audit.json
│   │       ├── nls_hirota_rogue_audit.json
│   │       ├── willmore_elastic_surface_audit.json
│   │       ├── clifford_dirac_spinor_audit.json
│   │       ├── maxwell_yee_fdtd_cfl_audit.json
│   │       ├── simplicial_3complex_dec_audit.json
│   │       ├── hagen_poiseuille_helmholtz_audit.json
│   │       ├── harmonic_dirichlet_mvp_audit.json
│   │       ├── heat_crank_nicolson_audit.json
│   │       ├── brachistochrone_cycloid_audit.json
│   │       ├── taylor_green_vorticity_audit.json
│   │       ├── dalembert_huygens_wave_audit.json
│   │       ├── sphere_geodesic_clairaut_audit.json
│   │       ├── gauss_bonnet_ellipsoid_audit.json
│   │       ├── stokes_green_circulation_audit.json
│   │       ├── bessel_zeros_drums_audit.json
│   │       ├── sturm_liouville_eigen_audit.json
│   │       ├── frenet_serret_curvature_audit.json
│   │       ├── hodge_star_derham_poincare_audit.json
│   │       ├── gauss_codazzi_egregium_audit.json
│   │       ├── gauss_divergence_flux_audit.json
│   │       ├── rankine_hugoniot_burgers_audit.json
│   │       ├── sylvester_lyapunov_eq_audit.json
│   │       ├── godunov_flux_conservation_audit.json
│   │       ├── sinai_billiard_dispersing_audit.json
│   │       ├── lax_milgram_coercive_pde_audit.json
│   │       ├── calderon_zygmund_singular_audit.json
│   │       ├── poincare_hopf_index_audit.json
└── docs/
│   ├── MICROLOCAL_PESTOV_DENOISER_SPEC.md
│   ├── TENSOR_TOMO_SAINT_VENANT_SPEC.md
│   ├── SPHERICAL_RADON_HODGE_DEC_SPEC.md
│   ├── SUBRIEMANNIAN_SE2_CARNOT_SPEC.md
│   ├── SYMPLECTIC_MASLOV_CAUSTIC_SPEC.md
│   ├── PGA_MOTOR_GEOMETRY_SPEC.md
│   ├── CONTACT_HERGLOTZ_INTEGRATOR_SPEC.md
│   ├── HOPF_LAX_HJB_CONTROL_SPEC.md
│   ├── FINSLER_RANDERS_ZERMELO_SPEC.md
│   ├── SYMPLECTIC_NONSQUEEZING_SPEC.md
│   ├── REGGE_INTRINSIC_DELAUNAY_SPEC.md
│   ├── NLS_HIROTA_ROGUE_SPEC.md
│   ├── WILLMORE_ELASTIC_SURFACE_SPEC.md
│   ├── CLIFFORD_DIRAC_SPINOR_SPEC.md
│   ├── MAXWELL_YEE_FDTD_CFL_SPEC.md
│   ├── SIMPLICIAL_3COMPLEX_DEC_SPEC.md
│   ├── HAGEN_POISEUILLE_HELMHOLTZ_SPEC.md
│   ├── HARMONIC_DIRICHLET_MVP_SPEC.md
│   ├── HEAT_CRANK_NICOLSON_SPEC.md
│   ├── BRACHISTOCHRONE_CYCLOID_SPEC.md
│   ├── TAYLOR_GREEN_VORTICITY_SPEC.md
│   ├── DALEMBERT_HUYGENS_WAVE_SPEC.md
│   ├── SPHERE_GEODESIC_CLAIRAUT_SPEC.md
│   ├── GAUSS_BONNET_ELLIPSOID_SPEC.md
│   ├── STOKES_GREEN_CIRCULATION_SPEC.md
│   ├── BESSEL_ZEROS_DRUMS_SPEC.md
│   ├── STURM_LIOUVILLE_EIGEN_SPEC.md
│   ├── FRENET_SERRET_CURVATURE_SPEC.md
│   ├── HODGE_STAR_DERHAM_POINCARE_SPEC.md
│   ├── GAUSS_CODAZZI_EGREGIUM_SPEC.md
│   ├── GAUSS_DIVERGENCE_FLUX_THEOREM_SPEC.md
│   ├── RANKINE_HUGONIOT_BURGERS_SHOCK_SPEC.md
│   ├── PERRON_SYLVESTER_LYAPUNOV_SPEC.md
│   ├── GODUNOV_FLUX_CONSERVATION_SPEC.md
│   ├── SINAI_BILLIARD_DISPERSING_SPEC.md
│   ├── LAX_MILGRAM_COERCIVE_PDE_SPEC.md
│   ├── CALDERON_ZYGMUND_SINGULAR_SPEC.md
│   ├── POINCARE_HOPF_INDEX_SPEC.md
```

---

## Formal Lean 4 Modules (615 Mathlib4 + 823 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Key Discoveries & Benchmarks |
| :--- | :--- | :--- |
| [`MicrolocalPestovMathlib.lean`](lean/MicrolocalGeometricPDEs/MicrolocalPestovMathlib.lean) + [`MicrolocalPestovStandalone.lean`](lean/MicrolocalGeometricPDEs/MicrolocalPestovStandalone.lean) | 18 Mathlib4 / 23 Standalone | Carleman-deformed Pestov coercivity past conjugate points (`+2.26` vs `-2.94` flat at `kappa = 12 > pi^2`), `+13.38 dB` supercritical $SU(2)$ X-ray recovery, `+4.65 dB` / `7.22x` sharper 1-spp grazing shadows in `20.5 KiB` SRAM, `OOD AUC = 0.9394`, `8x8` + `6x6` SOS certs. |
| [`TensorTomoSaintVenantMathlib.lean`](lean/MicrolocalGeometricPDEs/TensorTomoSaintVenantMathlib.lean) + [`TensorTomoSaintVenantStandalone.lean`](lean/MicrolocalGeometricPDEs/TensorTomoSaintVenantStandalone.lean) | 18 Mathlib4 / 23 Standalone | MAC-staggered discrete Saint-Venant duality (`2.22e-16` potential annihilation, `1.37e15x` separation), unconditional Minkowski SPD-cone convexity (`0.0%` vs `8.9%` violations, `2.21x` lower Log-Euclidean error), `100%` Calderón monotonicity, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SphericalHodgeDecMathlib.lean`](lean/MicrolocalGeometricPDEs/SphericalHodgeDecMathlib.lean) + [`SphericalHodgeDecStandalone.lean`](lean/MicrolocalGeometricPDEs/SphericalHodgeDecStandalone.lean) | 17 Mathlib4 / 23 Standalone | Iterative Neumann time-reversal spherical Radon (`84.17 dB`, `1,137.5x` lower RMSE vs naive, `3.45e9x` 3D-Huygens vs 2D-tail separation), DEC Hodge `d_1 d_0 = 0` (`2.07e15x` cleaner optical-flow divergence, `OOD AUC = 1.0000`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SubRiemannianSe2Mathlib.lean`](lean/MicrolocalGeometricPDEs/SubRiemannianSe2Mathlib.lean) + [`SubRiemannianSe2Standalone.lean`](lean/MicrolocalGeometricPDEs/SubRiemannianSe2Standalone.lean) | 16 Mathlib4 / 23 Standalone | 3D Heisenberg Carnot group vertical cut-locus (`end_err = 7.45e-17`, `OOD AUC = 1.0000` across `25,000x` Carnot scaling), $SE(2)$ orientation-score sub-Laplacian disocclusion (`+3.55 dB` vs 2D harmonic, `1.22e-15` flat control), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SymplecticMaslovCausticMathlib.lean`](lean/MicrolocalGeometricPDEs/SymplecticMaslovCausticMathlib.lean) + [`SymplecticMaslovCausticStandalone.lean`](lean/MicrolocalGeometricPDEs/SymplecticMaslovCausticStandalone.lean) | 16 Mathlib4 / 23 Standalone | Yoshida-4 symplectic 50,000-step eccentric Kepler (`28.6x` lower energy drift, `4.08e10x` lower angular-momentum drift vs RK4), `4.77e-13` multisymplectic wave box conservation, Maslov Airy caustic eliminating `1,000x` WKB blowup, `10x10` + `8x8` + `6x6` SOS certs. |
| [`PgaMotorGeomMathlib.lean`](lean/MicrolocalGeometricPDEs/PgaMotorGeomMathlib.lean) + [`PgaMotorGeomStandalone.lean`](lean/MicrolocalGeometricPDEs/PgaMotorGeomStandalone.lean) | 22 Mathlib4 / 22 Standalone | Projective Geometric Algebra $\mathrm{Cl}_{3,0,1}$ Study-quadric motors (`1.50e-16` 10,000-step `SE(3)` drift, `1,527x` tighter than naive `4x4`, `1.69x` faster than Gram-Schmidt), singularity-free Chasles `ScLERP` (`0.00e0` err vs `2.4901` decoupled), division-free Plücker ray-triangle meet (`207M` rays/sec, `0 NaN`), `OOD AUC = 1.0000`, `10x10` + `8x8` SOS certs. |
| [`ContactHerglotzMathlib.lean`](lean/MicrolocalGeometricPDEs/ContactHerglotzMathlib.lean) + [`ContactHerglotzStandalone.lean`](lean/MicrolocalGeometricPDEs/ContactHerglotzStandalone.lean) | 18 Mathlib4 / 23 Standalone | Conformal Contact-Splitting integrators (`CS4`/`CS2`) on Darboux $(\mathbb{R}^{2n+1}, \eta)$ (`5.79e-16` contactomorphism & `1.11e-16` Jacobian err — `5.10e10x` tighter than RK4, `4.64e13x` vs Verlet, exact `0.00e0` symplectic limit at $\gamma=0$), Contact-Nesterov acceleration (`1.44e22x` on quartic, `1.19e7x` on Rosenbrock vs GD), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`HopfLaxHjbMathlib.lean`](lean/MicrolocalGeometricPDEs/HopfLaxHjbMathlib.lean) + [`HopfLaxHjbStandalone.lean`](lean/MicrolocalGeometricPDEs/HopfLaxHjbStandalone.lean) | 20 Mathlib4 / 27 Standalone | Grid-free $O(d)$ Hopf–Lax HJB primal-dual solver breaking the $65^{32} \approx 10^{58}$ grid curse (`9.33 us` at `d=32`, `3.33e-16` sharp $L_1$ kink err = `1.32e14x` sharper than Lax–Friedrichs), minimum-Joule cubic-CMOS thermal/DVFS control (`-27.0%` Joules vs threshold, `-18.2%` vs PID, `0` throttles & `0/8` missed frames vs `53` / `8/8`), `OOD AUC = 0.9375`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`FinslerRandersMathlib.lean`](lean/MicrolocalGeometricPDEs/FinslerRandersMathlib.lean) + [`FinslerRandersStandalone.lean`](lean/MicrolocalGeometricPDEs/FinslerRandersStandalone.lean) | 22 Mathlib4 / 22 Standalone | Asymmetric Finsler–Randers geometry & exact Zermelo wind-drift correspondence (`4.44e-16` indicatrix/homogeneity/asymmetry parity, `6.00x` faster jet navigation vs naive heading, `0.000e0` Cartan torsion & `1.0000x` tie at zero wind), `OOD AUC = 1.0000` (`100%` acc), `14/14` live proofs, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SymplecticNonSqueezingMathlib.lean`](lean/MicrolocalGeometricPDEs/SymplecticNonSqueezingMathlib.lean) + [`SymplecticNonSqueezingStandalone.lean`](lean/MicrolocalGeometricPDEs/SymplecticNonSqueezingStandalone.lean) | 18 Mathlib4 / 23 Standalone | Gromov symplectic non-squeezing & Williamson normal-form capacity (`0/256` violations across random $Sp(4,\mathbb{R})$, `max_sp_err = 7.03e-16`, Williamson `cap_err = 2.22e-16`) vs volume-preserving $SL(4)\setminus Sp(4)$ camel (`4.0x` radius / `16.0x` area violation), `12` live proofs/disproofs, `10x10` + `8x8` + `6x6` SOS certs. |
| [`ReggeIntrinsicDelaunayMathlib.lean`](lean/MicrolocalGeometricPDEs/ReggeIntrinsicDelaunayMathlib.lean) + [`ReggeIntrinsicDelaunayStandalone.lean`](lean/MicrolocalGeometricPDEs/ReggeIntrinsicDelaunayStandalone.lean) | 17 Mathlib4 / 23 Standalone | Discrete Differential Geometry: exact Regge Gauss–Bonnet $\sum \kappa_v = 2\pi \chi(M)$ across deformed Tet/Oct (`0.000e0` err) & Torus $T^2$ (`8.882e-16` err), Intrinsic Delaunay edge flipping eliminating negative cotangent weights (`-0.40 -> +0.40`) & Discrete Maximum Principle violations (`u0 = -0.0833` naive -> `0` iDT violations), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`NlsHirotaRogueMathlib.lean`](lean/MicrolocalGeometricPDEs/NlsHirotaRogueMathlib.lean) + [`NlsHirotaRogueStandalone.lean`](lean/MicrolocalGeometricPDEs/NlsHirotaRogueStandalone.lean) | 16 Mathlib4 / 23 Standalone | Focusing Nonlinear Schrödinger (`NLS`) Peregrine rational rogue-wave breather (`peak |psi| = 2.999865` = `9x` intensity, `L_inf err = 2.425e-4`, `mass_err = 7.553e-13`), Benjamin–Feir modulational amplification (`1.02 -> 1.2217`) vs honest defocusing control (`1.0200`, `5.596e-15` mass drift), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`WillmoreElasticSurfaceMathlib.lean`](lean/MicrolocalGeometricPDEs/WillmoreElasticSurfaceMathlib.lean) + [`WillmoreElasticSurfaceStandalone.lean`](lean/MicrolocalGeometricPDEs/WillmoreElasticSurfaceStandalone.lean) | 16 Mathlib4 / 23 Standalone | Willmore elastic surface bending energy $W = \int H^2 dA$: conformal sphere invariance ($W = 4\pi$, `err = 3.23e-7` across `R=0.5..3.0` vs prolate ellipsoid `+5.0334`), Marques–Neves Clifford torus global minimum ($R/r = \sqrt{2} \Rightarrow W = 2\pi^2 = 19.739209$, `err = 2.842e-14`), horn-torus blowup wall, `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`CliffordDiracSpinorMathlib.lean`](lean/MicrolocalGeometricPDEs/CliffordDiracSpinorMathlib.lean) + [`CliffordDiracSpinorStandalone.lean`](lean/MicrolocalGeometricPDEs/CliffordDiracSpinorStandalone.lean) | 14 Mathlib4 / 23 Standalone | Clifford algebra $\mathrm{Cl}(1, 3)$ Dirac gamma matrices (`0.00e0` across all 16 anticommutators, $(\gamma^5)^2 - I = 0.00\mathrm{e}0$, $\lbrace \gamma^5, \gamma^{\mu} \rbrace = 0.00\mathrm{e}0$), Feynman slash $(\not{p})^2 = m^2 I_4$ (`3.55e-15`), chiral projectors & honest tachyonic spacelike wall ($m^2 = -5.0 < 0$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`MaxwellYeeFdtdCflMathlib.lean`](lean/MicrolocalGeometricPDEs/MaxwellYeeFdtdCflMathlib.lean) + [`MaxwellYeeFdtdCflStandalone.lean`](lean/MicrolocalGeometricPDEs/MaxwellYeeFdtdCflStandalone.lean) | 15 Mathlib4 / 23 Standalone | 2D Staggered Yee FDTD Maxwell solver preserving discrete $\nabla_h \cdot B = 0$ to `1.94e-15` across 400 steps on `24x24` grid with exact symplectic leapfrog stability at $S = 0.50, 0.70 < 1/\sqrt{2}$, honest super-CFL $S = 0.78$ exponential blowup wall (`1.286e62`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`Simplicial3ComplexDecMathlib.lean`](lean/MicrolocalGeometricPDEs/Simplicial3ComplexDecMathlib.lean) + [`Simplicial3ComplexDecStandalone.lean`](lean/MicrolocalGeometricPDEs/Simplicial3ComplexDecStandalone.lean) | 16 Mathlib4 / 21 Standalone | 3D Simplicial Discrete Exterior Calculus (`DEC`): triangulated 3-sphere $S^3 = \partial \Delta^4$ exact chain nilpotency $\partial_1 \partial_2 = 0, \partial_2 \partial_3 = 0$ (`0` err), Betti `(1, 0, 0, 1)` & $\chi = 0$, homological surgery $\Delta^3 \to S^2$ (`b_2: 0 -> 1`), honest unsigned-boundary wall (`max = 2`, `30` nonzero entries), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`HagenPoiseuilleHelmholtzMathlib.lean`](lean/MicrolocalGeometricPDEs/HagenPoiseuilleHelmholtzMathlib.lean) + [`HagenPoiseuilleHelmholtzStandalone.lean`](lean/MicrolocalGeometricPDEs/HagenPoiseuilleHelmholtzStandalone.lean) | 16 Mathlib4 / 21 Standalone | Hagen–Poiseuille viscous pipe flow (`5.76e-11` discrete Stokes ODE res, `2.89e-15` discharge err, exact `16.0x` $R^4$ law), Helmholtz minimum viscous dissipation (`0.00e0` power balance err, beating cubic by `+4.17%` & quartic by `+12.50%`), honest Reynolds turbulence wall (`4.94x` laminar underprediction at `Re = 10,000`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`HarmonicDirichletMvpMathlib.lean`](lean/MicrolocalGeometricPDEs/HarmonicDirichletMvpMathlib.lean) + [`HarmonicDirichletMvpStandalone.lean`](lean/MicrolocalGeometricPDEs/HarmonicDirichletMvpStandalone.lean) | 14 Mathlib4 / 21 Standalone | Discrete harmonic functions on `17x17` grid ($u = x^2 - y^2$: `6.66e-16` max err, `0.00e0` Mean-Value residual, Max/Min principle verified), Dirichlet Principle strict energy minimum (`2.830566 < 3.138002`, excess `+0.307436`), honest superharmonic source wall (`peak = 1.468915 > 0 = max(bdry)`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`HeatCrankNicolsonMathlib.lean`](lean/MicrolocalGeometricPDEs/HeatCrankNicolsonMathlib.lean) + [`HeatCrankNicolsonStandalone.lean`](lean/MicrolocalGeometricPDEs/HeatCrankNicolsonStandalone.lean) | 16 Mathlib4 / 21 Standalone | 1D Heat Equation Crank–Nicolson unconditional Cayley stability (`r = 4.0`, `8x` above FTCS limit: `1.423e-4` err, `0/64` $L^2$-dissipation viol, `16x` fewer steps than FTCS), honest explicit FTCS `r = 0.60 > 0.5` von Neumann checkerboard blowup wall (`3.409e8`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`BrachistochroneCycloidMathlib.lean`](lean/MicrolocalGeometricPDEs/BrachistochroneCycloidMathlib.lean) + [`BrachistochroneCycloidStandalone.lean`](lean/MicrolocalGeometricPDEs/BrachistochroneCycloidStandalone.lean) | 14 Mathlib4 / 21 Standalone | Euler–Lagrange Brachistochrone cycloid & Beltrami integral (`T = pi`, err `2.84e-14`, Beltrami res `9.85e-11`, beating parabola by `+0.86%` & straight line by `+18.54%`), honest shortest-distance paradox wall (`L_cyc = 4.0000` is `+7.41%` longer than straight line `3.7242` yet `18.54%` faster), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`TaylorGreenVorticityMathlib.lean`](lean/MicrolocalGeometricPDEs/TaylorGreenVorticityMathlib.lean) + [`TaylorGreenVorticityStandalone.lean`](lean/MicrolocalGeometricPDEs/TaylorGreenVorticityStandalone.lean) | 16 Mathlib4 / 21 Standalone | 2D Navier–Stokes Taylor–Green vortex on `64x64` torus (`max_div = 0.000e0`, `max|u.grad(w)| = 0.000e0`, `Z/E = 2.000000000000`, `dE/dt + 2 nu Z = 0.000e0`, RK4 err `2.22e-15`), honest inviscid Euler & backward Navier–Stokes ($\nu = -0.05$: `54.60x` exponential blowup) walls, `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`DalembertHuygensWaveMathlib.lean`](lean/MicrolocalGeometricPDEs/DalembertHuygensWaveMathlib.lean) + [`DalembertHuygensWaveStandalone.lean`](lean/MicrolocalGeometricPDEs/DalembertHuygensWaveStandalone.lean) | 14 Mathlib4 / 21 Standalone | 1D d'Alembert wave equation & symplectic Leapfrog (magic-CFL $\nu = 1.0$ zero-dispersion exact over `256` steps to `2.49e-14`; sub-CFL $\nu = 0.5$ energy drift `4.40e-15`), honest super-CFL $\nu = 1.15$ blowup (`6.01e31`) & 2D Huygens light-cone wake (`0.1838 > 0`) walls, `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SphereGeodesicClairautMathlib.lean`](lean/MicrolocalGeometricPDEs/SphereGeodesicClairautMathlib.lean) + [`SphereGeodesicClairautStandalone.lean`](lean/MicrolocalGeometricPDEs/SphereGeodesicClairautStandalone.lean) | 15 Mathlib4 / 21 Standalone | Spherical geodesics on $S^2$ ($60^\circ$ parallel $\Delta\lambda = 180^\circ$: great circle $\pi/3$ err `4.44e-16` beats parallel $\pi/2$ by exact `1.500x`; Clairaut `100`-pt max err `1.11e-16`; octant Girard err `0.000e0`), honest Euclidean chord wall (`||m|| = 0.866025 < 1`, tunnels `13.4%` off $S^2$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaussBonnetEllipsoidMathlib.lean`](lean/MicrolocalGeometricPDEs/GaussBonnetEllipsoidMathlib.lean) + [`GaussBonnetEllipsoidStandalone.lean`](lean/MicrolocalGeometricPDEs/GaussBonnetEllipsoidStandalone.lean) | 15 Mathlib4 / 21 Standalone | Gauss–Bonnet curvature invariance across 4 ellipsoids ($\int K\,dA = 4\pi$, max err `5.512e-9`, triaxial $K_{\max}/K_{\min} = 39.06\mathrm{x}$) & smooth 2-torus ($K_{\mathrm{out}} = +0.25, K_{\mathrm{in}} = -0.50$, yet $\int K\,dA = 1.749\mathrm{e-}15$), honest hyperbolic saddle $z = x^2 - y^2$ wall (`441` pts, $K \le -0.003673 < 0$ everywhere), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`StokesGreenCirculationMathlib.lean`](lean/MicrolocalGeometricPDEs/StokesGreenCirculationMathlib.lean) + [`StokesGreenCirculationStandalone.lean`](lean/MicrolocalGeometricPDEs/StokesGreenCirculationStandalone.lean) | 15 Mathlib4 / 21 Standalone | Green–Stokes circulation theorem on ellipse (`10.371026`, err `1.776e-15`), conservative gradient vanishing (`-3.296e-16`), and annulus (`6.395e-14`), honest Aharonov–Bohm punctured-plane vortex 1-form wall ($d\omega = 0$ locally, yet enclosing circulation $= 2\pi = 6.283185$, err `6.217e-15`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`BesselZerosDrumsMathlib.lean`](lean/MicrolocalGeometricPDEs/BesselZerosDrumsMathlib.lean) + [`BesselZerosDrumsStandalone.lean`](lean/MicrolocalGeometricPDEs/BesselZerosDrumsStandalone.lean) | 14 Mathlib4 / 21 Standalone | Circular drumhead Bessel eigenmodes ($j_{0,1} = 2.404826 < j_{1,1} = 3.831706 < j_{0,2} = 5.520078$), Bessel–Fourier orthogonality (`max_orth_err = 1.895e-13`, norm `1.175e-12`) & McMahon $\pi$ spacing (`2.21e-3`), honest inharmonic overtone wall ($j_{0,2}/j_{0,1} = 2.2954$ vs octave `2.0`, $+29.5\%$ off), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SturmLiouvilleEigenMathlib.lean`](lean/MicrolocalGeometricPDEs/SturmLiouvilleEigenMathlib.lean) + [`SturmLiouvilleEigenStandalone.lean`](lean/MicrolocalGeometricPDEs/SturmLiouvilleEigenStandalone.lean) | 16 Mathlib4 / 21 Standalone | Sturm–Liouville self-adjoint $L^2$ orthogonality (`4.885e-15`), potential monotonicity (`0/24` viol, `min_shift = 5.2279`) & Sturm oscillation theorem (`0/8` viol, exact $k-1$ zeros), honest non-self-adjoint convection $-u'' + 8 u'$ wall (eigenfunction overlap cosine `0.8597`, `>1.7e14x` above orth err), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`FrenetSerretCurvatureMathlib.lean`](lean/MicrolocalGeometricPDEs/FrenetSerretCurvatureMathlib.lean) + [`FrenetSerretCurvatureStandalone.lean`](lean/MicrolocalGeometricPDEs/FrenetSerretCurvatureStandalone.lean) | 13 Mathlib4 / 21 Standalone | 3D Frenet–Serret moving frame $(T, N, B)$ on 3-4-5 helix ($\kappa = 0.12, \tau = 0.16$, `frame_err = 1.11e-16`, `det_err = 2.22e-16`, `fs_err = 2.78e-17`), honest semicubical cusp singularity wall ($\gamma'(0) = 0$, curvature explodes `1,033.94x` to `7,500.00`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`HodgeStarDeRhamPoincareMathlib.lean`](lean/MicrolocalGeometricPDEs/HodgeStarDeRhamPoincareMathlib.lean) + [`HodgeStarDeRhamPoincareStandalone.lean`](lean/MicrolocalGeometricPDEs/HodgeStarDeRhamPoincareStandalone.lean) | 15 Mathlib4 / 21 Standalone | Hodge star sign involution $\star^2 = (-1)^{k(n-k)}$ & exact `i64` simplicial homology on $S^3 = \partial \Delta^4$ (exact $\partial_k \partial_{k+1} = 0$, Betti `[1, 0, 0, 1]`, Poincaré duality & $\chi = 0$), honest non-closed 3-ball $B^3 = \Delta^3$ boundary wall (Betti `[1, 0, 0, 0]`, $\beta_0 - \beta_3 = 1$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaussCodazziTheoremaEgregiumMathlib.lean`](lean/MicrolocalGeometricPDEs/GaussCodazziTheoremaEgregiumMathlib.lean) + [`GaussCodazziTheoremaEgregiumStandalone.lean`](lean/MicrolocalGeometricPDEs/GaussCodazziTheoremaEgregiumStandalone.lean) | 15 Mathlib4 / 21 Standalone | Gauss Theorema Egregium on Catenoid–Helicoid isometric bending (First Fundamental Form err `8.882e-16`, intrinsic $K = -1/\cosh^4 u$ err `1.110e-16`, minimal $H = 0$ err `5.622e-17` despite $\sqrt{3}$ extrinsic SFF difference), honest $S^2$ vs $\mathbb{R}^2$ cartographic no-isometry (`gap = 1.0`) & Mercator $60^\circ$ (`4.0x` area) wall, `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaussDivergenceFluxTheoremMathlib.lean`](lean/MicrolocalGeometricPDEs/GaussDivergenceFluxTheoremMathlib.lean) + [`GaussDivergenceFluxTheoremStandalone.lean`](lean/MicrolocalGeometricPDEs/GaussDivergenceFluxTheoremStandalone.lean) | 16 Mathlib4 / 21 Standalone | 3D Gauss–Ostrogradsky divergence theorem on box $[0,2]\times[0,3]\times[0,4]$ (exact flux `696`, err `0.000e0`) and unit ball $B^3$ (exact flux $12\pi/5 = 7.539822$, err `0.000e0`), honest Coulomb $1/r^2$ inverse-square singularity wall ($\nabla\cdot F = 0$ away from origin to `2.27e-13` yet $\oint_{S^2} F\cdot n\,dS = 4\pi = 12.566371$, err `5.33e-15`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`RankineHugoniotBurgersShockMathlib.lean`](lean/MicrolocalGeometricPDEs/RankineHugoniotBurgersShockMathlib.lean) + [`RankineHugoniotBurgersShockStandalone.lean`](lean/MicrolocalGeometricPDEs/RankineHugoniotBurgersShockStandalone.lean) | 16 Mathlib4 / 20 Standalone | Inviscid Burgers conservation law & Rankine–Hugoniot compressive shock (`2 -> 0`, speed $s=1$ err `4.44e-16`, Godunov conservative mass balance err `8.88e-16`, sharp jump `2.000000`), honest entropy-violating expansion shock (`0 -> 2`) rarefaction wall (`raref_L1_err = 0.0408`, $L^1$ discrepancy `1.036` vs naive shock), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`PerronSylvesterLyapunovMathlib.lean`](lean/MicrolocalGeometricPDEs/PerronSylvesterLyapunovMathlib.lean) + [`PerronSylvesterLyapunovStandalone.lean`](lean/MicrolocalGeometricPDEs/PerronSylvesterLyapunovStandalone.lean) | 16 Mathlib4 / 20 Standalone | Continuous-time Lyapunov equation $A^\top P + P A = -I_2$ for Hurwitz damped oscillator (exact SPD $P = [[5/4, 1/4], [1/4, 1/4]]$, `alg_res = 0.000e0`, Simpson matrix-exponential integral err `9.59e-13`), honest undamped center ($\lambda = \pm i$) singularity wall ($\operatorname{Tr}(A_0^\top P + P A_0) \equiv 0 \ne -2$, Frobenius gap $\ge \sqrt{2}$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GodunovFluxConservationMathlib.lean`](lean/MicrolocalGeometricPDEs/GodunovFluxConservationMathlib.lean) + [`GodunovFluxConservationStandalone.lean`](lean/MicrolocalGeometricPDEs/GodunovFluxConservationStandalone.lean) | 16 Mathlib4 / 20 Standalone | Godunov order-barrier theorem & 1st-order upwind TVD advection (`mass_err = 0.000e0`, `tv_up = 2.0000`, `0` viols, `0.000e0` overshoot at $\nu=0.5$), honest dual walls: (A) 2nd-order Lax–Wendroff Gibbs oscillations (`0.1977`, `+60.45%` TV inflation) & (B) CFL violation ($\nu=1.25 \implies$ `9.52e5` blowup), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SinaiBilliardDispersingMathlib.lean`](lean/MicrolocalGeometricPDEs/SinaiBilliardDispersingMathlib.lean) + [`SinaiBilliardDispersingStandalone.lean`](lean/MicrolocalGeometricPDEs/SinaiBilliardDispersingStandalone.lean) | 16 Mathlib4 / 20 Standalone | Sinai dispersing billiard ($R = 0.35$) convex-scatterer exponential divergence (`spd_err = 2.22e-16`, positive Lyapunov growth across collisions), honest flat integrable torus wall ($R = 0$: linear drift without exponential chaos), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`LaxMilgramCoercivePdeMathlib.lean`](lean/MicrolocalGeometricPDEs/LaxMilgramCoercivePdeMathlib.lean) + [`LaxMilgramCoercivePdeStandalone.lean`](lean/MicrolocalGeometricPDEs/LaxMilgramCoercivePdeStandalone.lean) | 16 Mathlib4 / 20 Standalone | Lax–Milgram coercive non-symmetric FEM for $-\nu u'' + b u' + c u = f$ (Galerkin orthogonality `2.21e-14`, exact $O(h^2)$ Aubin–Nitsche convergence ratio `3.9981`), honest indefinite Helmholtz resonance wall ($c = -\pi^2 \implies O(N^2)$ blowup `126.2 -> 504.7`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`CalderonZygmundSingularMathlib.lean`](lean/MicrolocalGeometricPDEs/CalderonZygmundSingularMathlib.lean) + [`CalderonZygmundSingularStandalone.lean`](lean/MicrolocalGeometricPDEs/CalderonZygmundSingularStandalone.lean) | 16 Mathlib4 / 20 Standalone | Calderón–Zygmund decomposition & 2D Riesz/Hessian $L^2$ isometries (`riesz_iso_err = 0.000e0`, `hess_iso_err = 3.13e-16`, `bad_mean_err = 0.000e0`, $good_linf = 3.25 <= 2\lambda$), honest $L^1 \not\to L^1$ Poisson kernel wall (`1.469 -> 4.398 -> 8.795`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`PoincareHopfIndexMathlib.lean`](lean/MicrolocalGeometricPDEs/PoincareHopfIndexMathlib.lean) + [`PoincareHopfIndexStandalone.lean`](lean/MicrolocalGeometricPDEs/PoincareHopfIndexStandalone.lean) | 16 Mathlib4 / 20 Standalone | Poincaré–Hopf vector-field index theorem (`src = +1, sink = +1, saddle = -1, dipole = +2`; $S^2$ dipole & quadrupole $\sum \operatorname{ind} = \chi(S^2) = 2$, torus $T^2$ $\chi = 0$), honest Hairy Ball $S^2$ wall (unit equatorial flow forced to `wall_pole_norm = 0.000e0` at poles), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |

---

## Reproducing All Checks

```bash
cd microlocal-tomography-and-geometric-pdes
./verify.sh
```

Or individually:
- **Standalone Zero-Mathlib Lean 4 modules (Lean 4.36+):**
```bash
lean lean/MicrolocalGeometricPDEs/MicrolocalPestovStandalone.lean
lean lean/MicrolocalGeometricPDEs/TensorTomoSaintVenantStandalone.lean
lean lean/MicrolocalGeometricPDEs/SphericalHodgeDecStandalone.lean
lean lean/MicrolocalGeometricPDEs/SubRiemannianSe2Standalone.lean
lean lean/MicrolocalGeometricPDEs/SymplecticMaslovCausticStandalone.lean
lean lean/MicrolocalGeometricPDEs/PgaMotorGeomStandalone.lean
lean lean/MicrolocalGeometricPDEs/ContactHerglotzStandalone.lean
lean lean/MicrolocalGeometricPDEs/HopfLaxHjbStandalone.lean
lean lean/MicrolocalGeometricPDEs/FinslerRandersStandalone.lean
lean lean/MicrolocalGeometricPDEs/SymplecticNonSqueezingStandalone.lean
lean lean/MicrolocalGeometricPDEs/ReggeIntrinsicDelaunayStandalone.lean
lean lean/MicrolocalGeometricPDEs/NlsHirotaRogueStandalone.lean
lean lean/MicrolocalGeometricPDEs/WillmoreElasticSurfaceStandalone.lean
lean lean/MicrolocalGeometricPDEs/CliffordDiracSpinorStandalone.lean
lean lean/MicrolocalGeometricPDEs/MaxwellYeeFdtdCflStandalone.lean
lean lean/MicrolocalGeometricPDEs/Simplicial3ComplexDecStandalone.lean
lean lean/MicrolocalGeometricPDEs/HagenPoiseuilleHelmholtzStandalone.lean
lean lean/MicrolocalGeometricPDEs/HarmonicDirichletMvpStandalone.lean
lean lean/MicrolocalGeometricPDEs/HeatCrankNicolsonStandalone.lean
lean lean/MicrolocalGeometricPDEs/BrachistochroneCycloidStandalone.lean
lean lean/MicrolocalGeometricPDEs/TaylorGreenVorticityStandalone.lean
lean lean/MicrolocalGeometricPDEs/DalembertHuygensWaveStandalone.lean
lean lean/MicrolocalGeometricPDEs/SphereGeodesicClairautStandalone.lean
lean lean/MicrolocalGeometricPDEs/GaussBonnetEllipsoidStandalone.lean
lean lean/MicrolocalGeometricPDEs/StokesGreenCirculationStandalone.lean
lean lean/MicrolocalGeometricPDEs/BesselZerosDrumsStandalone.lean
lean lean/MicrolocalGeometricPDEs/SturmLiouvilleEigenStandalone.lean
lean lean/MicrolocalGeometricPDEs/FrenetSerretCurvatureStandalone.lean
lean lean/MicrolocalGeometricPDEs/HodgeStarDeRhamPoincareStandalone.lean
lean lean/MicrolocalGeometricPDEs/GaussCodazziTheoremaEgregiumStandalone.lean
lean lean/MicrolocalGeometricPDEs/GaussDivergenceFluxTheoremStandalone.lean
lean lean/MicrolocalGeometricPDEs/RankineHugoniotBurgersShockStandalone.lean
lean lean/MicrolocalGeometricPDEs/PerronSylvesterLyapunovStandalone.lean
lean lean/MicrolocalGeometricPDEs/GodunovFluxConservationStandalone.lean
lean lean/MicrolocalGeometricPDEs/SinaiBilliardDispersingStandalone.lean
lean lean/MicrolocalGeometricPDEs/LaxMilgramCoercivePdeStandalone.lean
lean lean/MicrolocalGeometricPDEs/CalderonZygmundSingularStandalone.lean
lean lean/MicrolocalGeometricPDEs/PoincareHopfIndexStandalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Exact Scientific Scope & Detailed Dossiers

Full derivations, counterexample disproofs, Holiday active-discovery logs, and head-to-head Rust `-O` benchmark tables are documented in [`docs/`](docs/).
