# Topological Photonics, Non-Hermitian Skin Effect & Non-Equilibrium Physics — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers spanning chiral-protected SSH topological waveguides, imaginary-gauge Hatano–Nelson non-Hermitian skin-effect stabilization, PT-symmetric exceptional-point sensors, and non-equilibrium thermodynamic / Floquet / integrable wave physics.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 80 Lean 4 modules.
- **100% clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or purely constructive).
- **Zero external Rust crates** in all 40 numerical verifiers (`tokens_seen_by_core == 0`).

---

## Directory Structure

```text
topological-and-nonequilibrium-physics/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated kernel, axiom, hygiene & Rust verifier
├── lean/
│   ├── TopologicalNoneqPhysics.lean
│   └── TopologicalNoneqPhysics/
│   │   ├── TopologicalPhotonicsMathlib.lean
│   │   ├── TopologicalPhotonicsStandalone.lean
│   │   ├── IntegrableLaxTodaMathlib.lean
│   │   ├── IntegrableLaxTodaStandalone.lean
│   │   ├── FloquetBerryHolonomyMathlib.lean
│   │   ├── FloquetBerryHolonomyStandalone.lean
│   │   ├── FokkerPlanckLangevinMathlib.lean
│   │   ├── FokkerPlanckLangevinStandalone.lean
│   │   ├── GenericMetriplecticMathlib.lean
│   │   ├── GenericMetriplecticStandalone.lean
│   │   ├── LiePoissonNambuMathlib.lean
│   │   ├── LiePoissonNambuStandalone.lean
│   │   ├── StochasticThermoMathlib.lean
│   │   ├── StochasticThermoStandalone.lean
│   │   ├── MagneticLaplacianChiralMathlib.lean
│   │   ├── MagneticLaplacianChiralStandalone.lean
│   │   ├── TemperleyLiebAnyonMathlib.lean
│   │   ├── TemperleyLiebAnyonStandalone.lean
│   │   ├── KdvHirotaSolitonMathlib.lean
│   │   ├── KdvHirotaSolitonStandalone.lean
│   │   ├── KitaevMajoranaChainMathlib.lean
│   │   ├── KitaevMajoranaChainStandalone.lean
│   │   ├── QuantumWalkGroverMathlib.lean
│   │   ├── QuantumWalkGroverStandalone.lean
│   │   ├── GaussAgmEllipticMathlib.lean
│   │   ├── GaussAgmEllipticStandalone.lean
│   │   ├── AndersonLocalizationTransferMathlib.lean
│   │   ├── AndersonLocalizationTransferStandalone.lean
│   │   ├── KeplerLrlSymplecticMathlib.lean
│   │   ├── KeplerLrlSymplecticStandalone.lean
│   │   ├── NoetherSymmetryConservationMathlib.lean
│   │   ├── NoetherSymmetryConservationStandalone.lean
│   │   ├── QuantumTunnelingTransferMathlib.lean
│   │   ├── QuantumTunnelingTransferStandalone.lean
│   │   ├── CarnotClausiusThermoMathlib.lean
│   │   ├── CarnotClausiusThermoStandalone.lean
│   │   ├── LorentzMinkowskiBoostMathlib.lean
│   │   ├── LorentzMinkowskiBoostStandalone.lean
│   │   ├── TuringGrayScottDiffusionMathlib.lean
│   │   ├── TuringGrayScottDiffusionStandalone.lean
│   │   ├── HamiltonJacobiSymplecticMathlib.lean
│   │   ├── HamiltonJacobiSymplecticStandalone.lean
│   │   ├── OnsagerReciprocalLinearRespMathlib.lean
│   │   ├── OnsagerReciprocalLinearRespStandalone.lean
│   │   ├── GronwallBellmanPeanoOdeMathlib.lean
│   │   ├── GronwallBellmanPeanoOdeStandalone.lean
│   │   ├── ChernSimonsBerryCurvatureMathlib.lean
│   │   ├── ChernSimonsBerryCurvatureStandalone.lean
│   │   ├── KramersEscapeArrheniusBarrierMathlib.lean
│   │   ├── KramersEscapeArrheniusBarrierStandalone.lean
│   │   ├── FermiDiracSommerfeldGasMathlib.lean
│   │   ├── FermiDiracSommerfeldGasStandalone.lean
│   │   ├── LandauerSzilardErasureBoundMathlib.lean
│   │   ├── LandauerSzilardErasureBoundStandalone.lean
│   │   ├── TrotterSuzukiLieSplittingMathlib.lean
│   │   ├── TrotterSuzukiLieSplittingStandalone.lean
│   │   ├── LindbladGkslOpenQuantumMathlib.lean
│   │   ├── LindbladGkslOpenQuantumStandalone.lean
│   │   ├── TsirelsonChshBellBoundMathlib.lean
│   │   ├── TsirelsonChshBellBoundStandalone.lean
│   │   ├── GinzburgLandauSymmetryBreakMathlib.lean
│   │   ├── GinzburgLandauSymmetryBreakStandalone.lean
│   │   ├── KosterlitzThoulessVortexMathlib.lean
│   │   ├── KosterlitzThoulessVortexStandalone.lean
│   │   ├── StinespringKrausChannelMathlib.lean
│   │   ├── StinespringKrausChannelStandalone.lean
│   │   ├── KestenPercolationBond2dMathlib.lean
│   │   ├── KestenPercolationBond2dStandalone.lean
│   │   ├── HaldaneChernInsulatorMathlib.lean
│   │   ├── HaldaneChernInsulatorStandalone.lean
│   │   ├── CalogeroMoserIntegrableMathlib.lean
│   │   ├── CalogeroMoserIntegrableStandalone.lean
│   │   ├── PottsSpinModelTransferMathlib.lean
│   │   ├── PottsSpinModelTransferStandalone.lean
│   │   ├── GleasonFrameQuantumProbMathlib.lean
│   │   ├── GleasonFrameQuantumProbStandalone.lean
│   │   ├── PainleveTranscendentIsoMathlib.lean
│   │   ├── PainleveTranscendentIsoStandalone.lean
│   │   ├── ClebschGordanRacahSpinMathlib.lean
│   │   ├── ClebschGordanRacahSpinStandalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`topological_noneq_physics_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── topological_photonics_verifier.rs
│   │       ├── integrable_lax_toda_verifier.rs
│   │       ├── floquet_berry_verifier.rs
│   │       ├── fokker_planck_langevin_verifier.rs
│   │       ├── generic_metriplectic_verifier.rs
│   │       ├── lie_poisson_nambu_verifier.rs
│   │       ├── stochastic_thermo_verifier.rs
│   │       ├── magnetic_laplacian_chiral_verifier.rs
│   │       ├── temperley_lieb_anyon_verifier.rs
│   │       ├── kdv_hirota_soliton_verifier.rs
│   │       ├── kitaev_majorana_chain_verifier.rs
│   │       ├── quantum_walk_grover_verifier.rs
│   │       ├── gauss_agm_elliptic_verifier.rs
│   │       ├── anderson_localization_transfer_verifier.rs
│   │       ├── kepler_lrl_symplectic_verifier.rs
│   │       ├── noether_symmetry_conservation_verifier.rs
│   │       ├── quantum_tunneling_transfer_verifier.rs
│   │       ├── carnot_clausius_thermo_verifier.rs
│   │       ├── lorentz_minkowski_boost_verifier.rs
│   │       ├── turing_gray_scott_diffusion_verifier.rs
│   │       ├── hamilton_jacobi_symplectic_verifier.rs
│   │       ├── onsager_reciprocal_linear_resp_verifier.rs
│   │       ├── gronwall_bellman_peano_ode_verifier.rs
│   │       ├── chern_simons_berry_verifier.rs
│   │       ├── kramers_arrhenius_barrier_verifier.rs
│   │       ├── fermi_dirac_sommerfeld_verifier.rs
│   │       ├── landauer_erasure_thermo_verifier.rs
│   │       ├── trotter_suzuki_splitting_verifier.rs
│   │       ├── lindblad_gksl_open_quantum_verifier.rs
│   │       ├── tsirelson_chsh_bell_verifier.rs
│   │       ├── ginzburg_landau_symmetry_verifier.rs
│   │       ├── kosterlitz_thouless_vortex_verifier.rs
│   │       ├── stinespring_kraus_channel_verifier.rs
│   │       ├── kesten_percolation_2d_verifier.rs
│   │       ├── haldane_chern_insulator_verifier.rs
│   │       ├── calogero_moser_integrable_verifier.rs
│   │       ├── potts_spin_model_transfer_verifier.rs
│   │       ├── gleason_frame_quantum_prob_verifier.rs
│   │       ├── painleve_transcendent_isomono_verifier.rs
│   │       ├── clebsch_gordan_racah_spin_verifier.rs
│   └── results/
│   │       ├── topological_photonics_audit.json
│   │       ├── integrable_lax_toda_audit.json
│   │       ├── floquet_berry_audit.json
│   │       ├── fokker_planck_langevin_audit.json
│   │       ├── generic_metriplectic_audit.json
│   │       ├── lie_poisson_nambu_audit.json
│   │       ├── stochastic_thermo_audit.json
│   │       ├── magnetic_laplacian_chiral_audit.json
│   │       ├── temperley_lieb_anyon_audit.json
│   │       ├── kdv_hirota_soliton_audit.json
│   │       ├── kitaev_majorana_chain_audit.json
│   │       ├── quantum_walk_grover_audit.json
│   │       ├── gauss_agm_elliptic_audit.json
│   │       ├── anderson_localization_transfer_audit.json
│   │       ├── kepler_lrl_symplectic_audit.json
│   │       ├── noether_symmetry_conservation_audit.json
│   │       ├── quantum_tunneling_transfer_audit.json
│   │       ├── carnot_clausius_thermo_audit.json
│   │       ├── lorentz_minkowski_boost_audit.json
│   │       ├── turing_gray_scott_diffusion_audit.json
│   │       ├── hamilton_jacobi_symplectic_audit.json
│   │       ├── onsager_reciprocal_linear_resp_audit.json
│   │       ├── gronwall_bellman_peano_ode_audit.json
│   │       ├── chern_simons_berry_audit.json
│   │       ├── kramers_arrhenius_barrier_audit.json
│   │       ├── fermi_dirac_sommerfeld_audit.json
│   │       ├── landauer_erasure_thermo_audit.json
│   │       ├── trotter_suzuki_splitting_audit.json
│   │       ├── lindblad_gksl_open_quantum_audit.json
│   │       ├── tsirelson_chsh_bell_audit.json
│   │       ├── ginzburg_landau_symmetry_audit.json
│   │       ├── kosterlitz_thouless_vortex_audit.json
│   │       ├── stinespring_kraus_channel_audit.json
│   │       ├── kesten_percolation_2d_audit.json
│   │       ├── haldane_chern_insulator_audit.json
│   │       ├── calogero_moser_integrable_audit.json
│   │       ├── potts_spin_model_transfer_audit.json
│   │       ├── gleason_frame_quantum_prob_audit.json
│   │       ├── painleve_transcendent_isomono_audit.json
│   │       ├── clebsch_gordan_racah_spin_audit.json
└── docs/
│   ├── TOPOLOGICAL_NONHERMITIAN_PHOTONICS_SPEC.md
│   ├── INTEGRABLE_LAX_TODA_SPEC.md
│   ├── FLOQUET_BERRY_HOLONOMY_SPEC.md
│   ├── FOKKER_PLANCK_NONREV_SAMPLER_SPEC.md
│   ├── GENERIC_METRIPLECTIC_THERMO_SPEC.md
│   ├── LIE_POISSON_NAMBU_SPEC.md
│   ├── STOCHASTIC_THERMO_TUR_SPEC.md
│   ├── MAGNETIC_LAPLACIAN_CHIRAL_SPEC.md
│   ├── TEMPERLEY_LIEB_ANYON_SPEC.md
│   ├── KDV_HIROTA_SOLITON_SPEC.md
│   ├── KITAEV_MAJORANA_CHAIN_SPEC.md
│   ├── QUANTUM_WALK_GROVER_SPEC.md
│   ├── GAUSS_AGM_ELLIPTIC_SPEC.md
│   ├── ANDERSON_LOCALIZATION_TRANSFER_SPEC.md
│   ├── KEPLER_LRL_SYMPLECTIC_SPEC.md
│   ├── NOETHER_SYMMETRY_CONSERVATION_SPEC.md
│   ├── QUANTUM_TUNNELING_TRANSFER_SPEC.md
│   ├── CARNOT_CLAUSIUS_THERMO_SPEC.md
│   ├── LORENTZ_MINKOWSKI_BOOST_SPEC.md
│   ├── TURING_GRAY_SCOTT_DIFFUSION_SPEC.md
│   ├── HAMILTON_JACOBI_SYMPLECTIC_SPEC.md
│   ├── ONSAGER_RECIPROCAL_LINEAR_RESP_SPEC.md
│   ├── GRONWALL_BELLMAN_PEANO_ODE_SPEC.md
│   ├── CHERN_SIMONS_BERRY_CURVATURE_SPEC.md
│   ├── KRAMERS_ESCAPE_ARRHENIUS_BARRIER_SPEC.md
│   ├── FERMI_DIRAC_SOMMERFELD_GAS_SPEC.md
│   ├── LANDAUER_SZILARD_ERASURE_BOUND_SPEC.md
│   ├── TROTTER_SUZUKI_LIE_SPLITTING_SPEC.md
│   ├── LINDBLAD_GKSL_OPEN_QUANTUM_SPEC.md
│   ├── TSIRELSON_CHSH_BELL_BOUND_SPEC.md
│   ├── GINZBURG_LANDAU_SYMMETRY_BREAK_SPEC.md
│   ├── KOSTERLITZ_THOULESS_VORTEX_SPEC.md
│   ├── STINESPRING_KRAUS_CHANNEL_SPEC.md
│   ├── KESTEN_PERCOLATION_BOND_2D_SPEC.md
│   ├── HALDANE_CHERN_INSULATOR_SPEC.md
│   ├── CALOGERO_MOSER_INTEGRABLE_SPEC.md
│   ├── POTTS_SPIN_MODEL_TRANSFER_SPEC.md
│   ├── GLEASON_FRAME_QUANTUM_PROB_SPEC.md
│   ├── PAINLEVE_TRANSCENDENT_ISO_SPEC.md
│   ├── CLEBSCH_GORDAN_RACAH_SPIN_SPEC.md
```

---

## Formal Lean 4 Modules (644 Mathlib4 + 854 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Key Discoveries & Benchmarks |
| :--- | :--- | :--- |
| [`TopologicalPhotonicsMathlib.lean`](lean/TopologicalNoneqPhysics/TopologicalPhotonicsMathlib.lean) + [`TopologicalPhotonicsStandalone.lean`](lean/TopologicalNoneqPhysics/TopologicalPhotonicsStandalone.lean) | 18 Mathlib4 / 21 Standalone | Disorder-immune SSH topological waveguide (`6.49e6x` stronger zero-mode pinning under `30%` disorder, `99.23%` localization), Hatano–Nelson imaginary-gauge Hermitization (`2.22e-16` err at `3.07e5` skin ratio), PT exceptional-point `1,414.2x` amplification, `OOD AUC = 0.9583`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`IntegrableLaxTodaMathlib.lean`](lean/TopologicalNoneqPhysics/IntegrableLaxTodaMathlib.lean) + [`IntegrableLaxTodaStandalone.lean`](lean/TopologicalNoneqPhysics/IntegrableLaxTodaStandalone.lean) | 24 Mathlib4 / 24 Standalone | Shifted Wilkinson discrete-Toda QR eigensolver (`39.88x` wall speedup at `N=32`, `1.53e-16` Casimir invariance), exact Rutishauser QD-LR (`3.49e-16`), zero-dispersion 2-soliton head-on collision (`0.99999999` peak retention vs `0.6155` linear, `2.93e7x` `Tr(L^3)` FPU-beta separation), `OOD AUC = 0.9578`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`FloquetBerryHolonomyMathlib.lean`](lean/TopologicalNoneqPhysics/FloquetBerryHolonomyMathlib.lean) + [`FloquetBerryHolonomyStandalone.lean`](lean/TopologicalNoneqPhysics/FloquetBerryHolonomyStandalone.lean) | 18 Mathlib4 / 21 Standalone | Kapitza high-frequency inverted-pendulum dynamic stabilizer (`40.89x` excursion cut, `0%` escape vs `100%` tumble), gauge-invariant Pancharatnam–Bargmann Berry holonomy (`3.11e-15` $U(1)$ scramble invariance, `5.05e14x` tighter than naive tracking, `0.00e0` QGT err), Floquet Magnus $\pi$-wall certifier (`5.89x` HF gain, `2.33e-15` commuting control), `OOD AUC = 0.8681`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`FokkerPlanckLangevinMathlib.lean`](lean/TopologicalNoneqPhysics/FokkerPlanckLangevinMathlib.lean) + [`FokkerPlanckLangevinStandalone.lean`](lean/TopologicalNoneqPhysics/FokkerPlanckLangevinStandalone.lean) | 27 Mathlib4 / 26 Standalone | Divergence-free non-reversible antisymmetric curl-drift Langevin sampler preserving exact Gibbs invariance (`0.00e0` flux err) while lifting spectral gap `10.50x` at Jordan cusp $\gamma^{\ast}$, cutting Fokker–Planck KL `157.9x–6,908x`, and escaping deep Kramers wells (`204` vs `0` crossings, `12.6x` lower bias), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GenericMetriplecticMathlib.lean`](lean/TopologicalNoneqPhysics/GenericMetriplecticMathlib.lean) + [`GenericMetriplecticStandalone.lean`](lean/TopologicalNoneqPhysics/GenericMetriplecticStandalone.lean) | 18 Mathlib4 / 25 Standalone | Exact Gonzalez discrete-gradient GENERIC metriplectic integrator (`0.000e0` $L\nabla S$ & `1.24e-16` $M\nabla E$ degeneracy, `5.60e8x` tighter energy conservation than Coupled RK4 / `1.06e14x` vs naive damped RK4, `0/5,000` Second-Law violations & `1.25e6x` tighter on 8-node viscoelastic+Fourier lattice), `OOD AUC = 0.875`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`LiePoissonNambuMathlib.lean`](lean/TopologicalNoneqPhysics/LiePoissonNambuMathlib.lean) + [`LiePoissonNambuStandalone.lean`](lean/TopologicalNoneqPhysics/LiePoissonNambuStandalone.lean) | 24 Mathlib4 / 24 Standalone | Lie–Poisson `LP-Split4` coadjoint-orbit & Nambu 3-bracket double-invariant integrator (`6.45e-14` Casimir drift over 50,000 steps / `195` Dzhanibekov flips = `1.06e6x` tighter than RK4, `33.7x` tighter energy), Zeitlin $\mathfrak{su}(N)$ 2D-Euler vorticity (`2.79e5x` tighter $C_2$, `5.66e4x` tighter $C_3$), `20/20` live proofs, `10x10` + `8x8` + `6x6` SOS certs. |
| [`StochasticThermoMathlib.lean`](lean/TopologicalNoneqPhysics/StochasticThermoMathlib.lean) + [`StochasticThermoStandalone.lean`](lean/TopologicalNoneqPhysics/StochasticThermoStandalone.lean) | 17 Mathlib4 / 20 Standalone | Schmiedl–Seifert optimal jump protocols (`11.00x` vs adiabatic / `1.135x` vs linear) & Wasserstein-2 breathing-trap geodesic (`3.212x` dissipation cut), bidirectional Crooks `BAR` (`6.95x` lower RMSE than Jarzynski at high dissipation), exact Barato–Seifert TUR saturation (`Q = 2.0000165 >= 2.0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`MagneticLaplacianChiralMathlib.lean`](lean/TopologicalNoneqPhysics/MagneticLaplacianChiralMathlib.lean) + [`MagneticLaplacianChiralStandalone.lean`](lean/TopologicalNoneqPhysics/MagneticLaplacianChiralStandalone.lean) | 19 Mathlib4 / 23 Standalone | Directed Hermitian Magnetic Graph Laplacian $H^{(q)}$ & Aharonov–Bohm flux (`0.00e0–4.85e-17` $C_8$ spectrum err, `18/18 = 100%` chiral 3-cluster cyclic flow recovery with exact $2\pi/3$ phase lock where undirected Laplacian is blind, `2.35e-15` bidirectional control), `13` live proofs/disproofs, `10x10` + `8x8` + `6x6` SOS certs. |
| [`TemperleyLiebAnyonMathlib.lean`](lean/TopologicalNoneqPhysics/TemperleyLiebAnyonMathlib.lean) + [`TemperleyLiebAnyonStandalone.lean`](lean/TopologicalNoneqPhysics/TemperleyLiebAnyonStandalone.lean) | 15 Mathlib4 / 23 Standalone | Non-Abelian Fibonacci anyons ($d=\phi$), unitary $F$-matrix (`F^2-I = 1.11e-16`), Yang–Baxter braiding (`1.57e-16`), and Temperley–Lieb $\mathrm{TL}_3(\phi)$ algebra (`0.00e0–4.44e-16` err) vs broken-pentagon $d=2.0$ control (`0.1982` Yang–Baxter violation), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KdvHirotaSolitonMathlib.lean`](lean/TopologicalNoneqPhysics/KdvHirotaSolitonMathlib.lean) + [`KdvHirotaSolitonStandalone.lean`](lean/TopologicalNoneqPhysics/KdvHirotaSolitonStandalone.lean) | 15 Mathlib4 / 23 Standalone | Integrable Korteweg–de Vries (`KdV`) Hirota 2-soliton elastic collision conserving Miura hierarchy (`I1=8.80e-12, I2=1.51e-15, I3=3.09e-15`), exact nonlinear phase shift (`124,442x` cleaner than linear superposition), honest dispersionless Burgers shock wall (`t* = 0.2165`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KitaevMajoranaChainMathlib.lean`](lean/TopologicalNoneqPhysics/KitaevMajoranaChainMathlib.lean) + [`KitaevMajoranaChainStandalone.lean`](lean/TopologicalNoneqPhysics/KitaevMajoranaChainStandalone.lean) | 14 Mathlib4 / 23 Standalone | 1D Kitaev $p$-wave topological superconductor: sweet-spot Majorana edge zero mode (`E_0 = 4.291e-17`, exact bulk gap `2.000000`), `5.96e4x` exponential topological splitting protection across `L = 6..18`, honest trivial phase wall (`mu = 3.0 > 2t`, zero sub-gap modes), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`QuantumWalkGroverMathlib.lean`](lean/TopologicalNoneqPhysics/QuantumWalkGroverMathlib.lean) + [`QuantumWalkGroverStandalone.lean`](lean/TopologicalNoneqPhysics/QuantumWalkGroverStandalone.lean) | 15 Mathlib4 / 23 Standalone | Discrete-time Hadamard quantum walk (`|norm-1| = 1.05e-14`, `4.19x` faster ballistic $O(T)$ spread vs classical $O(\sqrt{T})$ at `T=60`) & Grover search (`N=256, k*=12`: `P = 0.999947`, `err = 2.44e-15`, `21.33x` higher success than classical; honest `k=25` over-rotation collapse `0.002301`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaussAgmEllipticMathlib.lean`](lean/TopologicalNoneqPhysics/GaussAgmEllipticMathlib.lean) + [`GaussAgmEllipticStandalone.lean`](lean/TopologicalNoneqPhysics/GaussAgmEllipticStandalone.lean) | 16 Mathlib4 / 21 Standalone | Gauss Arithmetic–Geometric Mean (`AGM`) quadratic convergence computing complete elliptic integral $K(k)$ in 4–5 iterations (`err = 2.89e-15` at $\theta_0 = 90^\circ$, `+18.03%` dilation; `2.4394x` at $\theta_0 = 170^\circ$), honest homoclinic separatrix logarithmic blowup wall (`9.6778x` at $k' = 10^{-6}$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`AndersonLocalizationTransferMathlib.lean`](lean/TopologicalNoneqPhysics/AndersonLocalizationTransferMathlib.lean) + [`AndersonLocalizationTransferStandalone.lean`](lean/TopologicalNoneqPhysics/AndersonLocalizationTransferStandalone.lean) | 13 Mathlib4 / 21 Standalone | 1D Anderson localization & Furstenberg $\mathrm{SL}(2,\mathbb{R})$ transfer-matrix products ($N=200{,}000$, `det_err = 0.00e0`, Thouless $W^2$ scaling `4.10x`), `8.04e3x` Landauer conductance suppression at $L=100, W=2.5$ vs clean Bloch $T=1.0$, honest Bloch $W=0$ (`gamma = 0.000e0`) & bandgap $\operatorname{acosh}(1.25) = \ln 2$ controls, `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KeplerLrlSymplecticMathlib.lean`](lean/TopologicalNoneqPhysics/KeplerLrlSymplecticMathlib.lean) + [`KeplerLrlSymplecticStandalone.lean`](lean/TopologicalNoneqPhysics/KeplerLrlSymplecticStandalone.lean) | 16 Mathlib4 / 21 Standalone | Kepler two-body hidden $\mathrm{SO}(4)$ Laplace–Runge–Lenz symmetry (5 eccentric $e = 0.6$ orbits via Yoshida-4: `max_L_err = 6.55e-15`, $\lvert A\rvert^2 = 1 + 2 E L^2$ err `1.11e-16`), Kepler Third Law (`0.00e0` err), honest hyperbolic escape wall ($v = 1.6 > \sqrt{2} \implies E = +0.28 > 0$, escapes to $r = 18.12$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`NoetherSymmetryConservationMathlib.lean`](lean/TopologicalNoneqPhysics/NoetherSymmetryConservationMathlib.lean) + [`NoetherSymmetryConservationStandalone.lean`](lean/TopologicalNoneqPhysics/NoetherSymmetryConservationStandalone.lean) | 16 Mathlib4 / 21 Standalone | Noether's First Theorem exact symmetry-conservation bijection (2-body central Verlet `10,000` steps: `dP = 6.96e-14`, `dL = 1.48e-13`, `dE = 1.15e-5`), anisotropic $\mathrm{SO}(2)$ breaking (`dE = 2.32e-6` vs `dL = 1.7433`), honest parametric pumping $k(t)$ wall (`dE = 6.9469` = `13.9x` initial energy), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`QuantumTunnelingTransferMathlib.lean`](lean/TopologicalNoneqPhysics/QuantumTunnelingTransferMathlib.lean) + [`QuantumTunnelingTransferStandalone.lean`](lean/TopologicalNoneqPhysics/QuantumTunnelingTransferStandalone.lean) | 11 Mathlib4 / 21 Standalone | 1D Quantum Tunneling barrier & transfer-matrix unitarity ($E = 2 < V_0 = 4$: `T = 0.055861` err `6.94e-18`, $\lvert R\rvert^2+\lvert T\rvert^2-1 = 3.33\mathrm{e-}16$, 100-energy sweep `6.66e-16`), Ramsauer–Townsend transparency (`1 - T = 0.000e0`), Gamow `4,317.6x` decay, honest classical turning-point `T = 0.0` wall, `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`CarnotClausiusThermoMathlib.lean`](lean/TopologicalNoneqPhysics/CarnotClausiusThermoMathlib.lean) + [`CarnotClausiusThermoStandalone.lean`](lean/TopologicalNoneqPhysics/CarnotClausiusThermoStandalone.lean) | 12 Mathlib4 / 21 Standalone | Reversible Carnot cycle (`600K/300K`: $\eta_C = 0.500000$, err `0.000e0`, Clausius $\oint dQ/T = 0.000\mathrm{e}0$) & 100-pair Curzon–Ahlborn domination (`0/100` viol, min gap `0.155504`), honest irreversible mixing wall (`600K+300K -> 450K`: $\Delta S_{\mathrm{univ}} = \ln(9/8) = 0.117783$, err `2.78e-17`, `51.47 J` lost exergy), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`LorentzMinkowskiBoostMathlib.lean`](lean/TopologicalNoneqPhysics/LorentzMinkowskiBoostMathlib.lean) + [`LorentzMinkowskiBoostStandalone.lean`](lean/TopologicalNoneqPhysics/LorentzMinkowskiBoostStandalone.lean) | 12 Mathlib4 / 21 Standalone | Special relativity Lorentz boost $\mathrm{SO}^{+}(1,1)$ across 76 event checks (`max_det_err = 8.882e-16`, `max_interval_err = 1.013e-13`, rapidity err `0.000e0`, $v_{\mathrm{rel}} = 40/41 < 1$, mass-shell err `0.000e0`), honest Galilean superluminal (`1.6c > c`) & null light-cone destruction (`0.96 != 0`) wall, `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`TuringGrayScottDiffusionMathlib.lean`](lean/TopologicalNoneqPhysics/TuringGrayScottDiffusionMathlib.lean) + [`TuringGrayScottDiffusionStandalone.lean`](lean/TopologicalNoneqPhysics/TuringGrayScottDiffusionStandalone.lean) | 16 Mathlib4 / 21 Standalone | Turing diffusion-driven instability on Schnakenberg morphogenesis (Hurwitz-stable ODE $\operatorname{tr} J = -0.2, \det J = 1$, yet $D_v/D_u = 30 > d_c = 8.5676$ drives $\det J(q_{\ast}) = -409/120 < 0$ & growth $+0.2758 > 0$), honest equal-diffusion wall ($D_u = D_v = 1 \implies \operatorname{Re}\lambda(q) \le -0.1 < 0$ for all $q$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`HamiltonJacobiSymplecticMathlib.lean`](lean/TopologicalNoneqPhysics/HamiltonJacobiSymplecticMathlib.lean) + [`HamiltonJacobiSymplecticStandalone.lean`](lean/TopologicalNoneqPhysics/HamiltonJacobiSymplecticStandalone.lean) | 16 Mathlib4 / 21 Standalone | Symplectic Störmer–Verlet Liouville phase-space volume preservation ($\det D\Phi = 1$ exact) & bounded shadow-Hamiltonian energy conservation, honest explicit Euler non-symplectic exponential energy blowup wall (`euler_ratio_100 = 2.0694`, blows past `1e6` by step 345), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`OnsagerReciprocalLinearRespMathlib.lean`](lean/TopologicalNoneqPhysics/OnsagerReciprocalLinearRespMathlib.lean) + [`OnsagerReciprocalLinearRespStandalone.lean`](lean/TopologicalNoneqPhysics/OnsagerReciprocalLinearRespStandalone.lean) | 16 Mathlib4 / 21 Standalone | Onsager reciprocity (`recip_err = 0.000e0`), strict positive entropy production ($\det L = 11$, $\sigma_{\min} = 4 - \sqrt{5}$) & Kelvin–Thomson $\Pi = T S$ (`5.551e-17`), honest magnetic Casimir–Hall skew (`gap = 8.0`, `diss = 0.0`) & Second-Law violation (`det = -1`, $\sigma = -3 < 0$) walls, `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GronwallBellmanPeanoOdeMathlib.lean`](lean/TopologicalNoneqPhysics/GronwallBellmanPeanoOdeMathlib.lean) + [`GronwallBellmanPeanoOdeStandalone.lean`](lean/TopologicalNoneqPhysics/GronwallBellmanPeanoOdeStandalone.lean) | 15 Mathlib4 / 21 Standalone | Grönwall–Bellman exponential envelope bound & Picard–Lipschitz uniqueness on damped Bernoulli / logistic ODEs (zero envelope violations across 2000 RK4 steps), honest non-Lipschitz Peano bifurcation wall ($\dot{y} = 2\sqrt{y}$, $y(0)=0$ admits $y_1 \equiv 0$ and $y_2 = t^2$, splitting by $4.0$ at $t=2$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`ChernSimonsBerryCurvatureMathlib.lean`](lean/TopologicalNoneqPhysics/ChernSimonsBerryCurvatureMathlib.lean) + [`ChernSimonsBerryCurvatureStandalone.lean`](lean/TopologicalNoneqPhysics/ChernSimonsBerryCurvatureStandalone.lean) | 13 Mathlib4 / 21 Standalone | Fukui–Hatsugai–Suzuki discrete Berry curvature & quantized QWZ Chern number ($C_1 = -1, +1, 0$ err $\le 1.22\text{e-}15$, local $U(1)$ gauge invariance `3.33e-16` across $32^2$ BZ), honest $m=0$ Dirac gap-closing wall ($\Delta_{\min} = 2.45\text{e-}16$, jump $\Delta C_1 = +2$) & naive connection gauge drift (`8.976`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KramersEscapeArrheniusBarrierMathlib.lean`](lean/TopologicalNoneqPhysics/KramersEscapeArrheniusBarrierMathlib.lean) + [`KramersEscapeArrheniusBarrierStandalone.lean`](lean/TopologicalNoneqPhysics/KramersEscapeArrheniusBarrierStandalone.lean) | 15 Mathlib4 / 21 Standalone | Eyring–Kramers double-well barrier escape ($U(x) = \frac{1}{4}(x^2-1)^2$, exact Pontryagin MFPT matching Kramers to `4.34%` at $\Delta U/T=10$ & `2.00%` at $\Delta U/T=20$, Arrhenius slope err `5.55e-17`), honest low-barrier $T=5.0$ high-temperature breakdown wall (`81.06%` error), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`FermiDiracSommerfeldGasMathlib.lean`](lean/TopologicalNoneqPhysics/FermiDiracSommerfeldGasMathlib.lean) + [`FermiDiracSommerfeldGasStandalone.lean`](lean/TopologicalNoneqPhysics/FermiDiracSommerfeldGasStandalone.lean) | 11 Mathlib4 / 21 Standalone | Fermi–Dirac particle–hole duality (`2.22e-16`), Sommerfeld low-$T$ 2D Fermi gas expansion ($E = \frac{\mu^2}{2} + \frac{\pi^2}{6}T^2$ err `7.11e-15`) & linear specific heat $C_V = \frac{\pi^2}{3}T$ (`2.41e-9`), honest classical Maxwell–Boltzmann Pauli-violation wall ($f_{\mathrm{MB}} = e^5 = 148.41 \gg 1$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`LandauerSzilardErasureBoundMathlib.lean`](lean/TopologicalNoneqPhysics/LandauerSzilardErasureBoundMathlib.lean) + [`LandauerSzilardErasureBoundStandalone.lean`](lean/TopologicalNoneqPhysics/LandauerSzilardErasureBoundStandalone.lean) | 14 Mathlib4 / 21 Standalone | Landauer–Szilárd 1-bit erasure work bound ($W_{\mathrm{qs}} = \ln 2$ err `4.44e-16`, biased $H_2(1/4)$ err `2.22e-16`) & Jarzynski equality (`err = 0.000e0`), honest irreversible sudden-quench wall ($W_{\mathrm{diss}} = 1.325\,T$, `2.885x` Landauer limit), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`TrotterSuzukiLieSplittingMathlib.lean`](lean/TopologicalNoneqPhysics/TrotterSuzukiLieSplittingMathlib.lean) + [`TrotterSuzukiLieSplittingStandalone.lean`](lean/TopologicalNoneqPhysics/TrotterSuzukiLieSplittingStandalone.lean) | 16 Mathlib4 / 20 Standalone | Lie–Trotter 1st-order (`2.004x` halving) vs Strang–Suzuki 2nd-order (`4.008x` halving, `163.37x` sharper at $N=64$) product splitting on $SU(2)$ ($H=X+Z$, unitarity err `3.55e-14`, commuting control `2.22e-16`), honest $N=1$ non-commuting $[X,Z] \ne 0$ wall (`err = 1.1303`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`LindbladGkslOpenQuantumMathlib.lean`](lean/TopologicalNoneqPhysics/LindbladGkslOpenQuantumMathlib.lean) + [`LindbladGkslOpenQuantumStandalone.lean`](lean/TopologicalNoneqPhysics/LindbladGkslOpenQuantumStandalone.lean) | 16 Mathlib4 / 20 Standalone | GKSL / Lindblad Markovian qubit master equation ($T_1=T_2=2.0 \le 2T_1$, trace err `1.55e-15`, RK4 err `8.95e-14`, $\lambda_{\min} = 0.00187 \ge 0$, purity `0.651 <= 1`), honest non-CPTP negative-dephasing ($\gamma_\phi = -0.5$) violation wall (purity `2.059 > 1`, unphysical $\lambda_{\min} = -0.383 < 0$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`TsirelsonChshBellBoundMathlib.lean`](lean/TopologicalNoneqPhysics/TsirelsonChshBellBoundMathlib.lean) + [`TsirelsonChshBellBoundStandalone.lean`](lean/TopologicalNoneqPhysics/TsirelsonChshBellBoundStandalone.lean) | 16 Mathlib4 / 20 Standalone | Bell–CHSH LHV bound (`0/16` viols, $\max \lvert S\rvert = 2$) & quantum Tsirelson ceiling ($\lvert S_Q\rvert = 2\sqrt{2}$ err `0.000e0`, Bell operator $\operatorname{Tr}(\mathcal{B}^2) = 16$ err `3.55e-15`), honest super-quantum Popescu–Rohrlich no-signaling box wall ($S_{\mathrm{PR}} = 4$, `+41.421%` above Tsirelson), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GinzburgLandauSymmetryBreakMathlib.lean`](lean/TopologicalNoneqPhysics/GinzburgLandauSymmetryBreakMathlib.lean) + [`GinzburgLandauSymmetryBreakStandalone.lean`](lean/TopologicalNoneqPhysics/GinzburgLandauSymmetryBreakStandalone.lean) | 16 Mathlib4 / 20 Standalone | Ginzburg–Landau $\phi^4$ spontaneous $\mathbb{Z}_2$ symmetry breaking (universal Landau factor-of-2 susceptibility ratio err `8.88e-16`, condensation energy err `2.22e-16`, $\mathbb{Z}_2$ vacua err `0.000e0`), honest inverted-quartic $b=-1$ thermodynamic vacuum collapse wall (`F(10) = -2450, F(100) = -24,995,000`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KosterlitzThoulessVortexMathlib.lean`](lean/TopologicalNoneqPhysics/KosterlitzThoulessVortexMathlib.lean) + [`KosterlitzThoulessVortexStandalone.lean`](lean/TopologicalNoneqPhysics/KosterlitzThoulessVortexStandalone.lean) | 16 Mathlib4 / 20 Standalone | BKT 2D XY topological vortex unbinding ($T_{\mathrm{BKT}} = \pi J / 2$, quantized plaquette winding `±1, 0` err `0.000e0`, Nelson–Kosterlitz $2/\pi$ jump err `0.000e0`, subcritical confinement `F = +14.47 > 0`), honest supercritical $T = 2 T_{\mathrm{BKT}}$ unbinding wall (`F = -28.94 < 0`, unbounded proliferation), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`StinespringKrausChannelMathlib.lean`](lean/TopologicalNoneqPhysics/StinespringKrausChannelMathlib.lean) + [`StinespringKrausChannelStandalone.lean`](lean/TopologicalNoneqPhysics/StinespringKrausChannelStandalone.lean) | 16 Mathlib4 / 20 Standalone | Stinespring–Kraus CPTP trace completeness (`max_tp_err = 0.000e0`, `0/5` Choi viols on $p \in [0, 4/3]$) & amplitude damping completeness (`0.000e0`), honest non-CP depolarizing ($p=1.6 \implies \lambda_0 = -0.20$) & positive-not-CP matrix transpose ($J(\mathcal{T}) = \frac{1}{2}\mathrm{SWAP}, \lambda_{\min} = -0.50$) walls, `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`KestenPercolationBond2dMathlib.lean`](lean/TopologicalNoneqPhysics/KestenPercolationBond2dMathlib.lean) + [`KestenPercolationBond2dStandalone.lean`](lean/TopologicalNoneqPhysics/KestenPercolationBond2dStandalone.lean) | 16 Mathlib4 / 20 Standalone | Kesten 2D bond percolation self-duality ($p_c = 1/2$: Wheatstone bridge `16/32` spanning configs, $R_5(1/2) = 1/2$ err `0.000e0`, duality err `2.22e-16`, RG slope $R_5'(1/2) = 13/8 = 1.625$ err `5.10e-12`), honest 1D chain no-percolation wall ($L=20, p=0.8 \implies P_{\mathrm{1D}} = 0.0115$ vs $R_5 = 0.9114$, `79.05x` collapse), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`HaldaneChernInsulatorMathlib.lean`](lean/TopologicalNoneqPhysics/HaldaneChernInsulatorMathlib.lean) + [`HaldaneChernInsulatorStandalone.lean`](lean/TopologicalNoneqPhysics/HaldaneChernInsulatorStandalone.lean) | 16 Mathlib4 / 21 Standalone | Haldane honeycomb Chern insulator with zero net magnetic flux (Fukui–Hatsugai–Suzuki $36\times 36$ BZ sum: $C = +1$ at $\phi=+\pi/2$, $C = -1$ at $\phi=-\pi/2$ err `< 1e-13`; Dirac gap closes at $K$ for $M_c = 0.9\sqrt{3}$, `8.01e-16`), honest trivial Semenoff-mass wall ($M=2.5 > M_c \implies C = 0$ to `2.86e-17` with open gap `1.882`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`CalogeroMoserIntegrableMathlib.lean`](lean/TopologicalNoneqPhysics/CalogeroMoserIntegrableMathlib.lean) + [`CalogeroMoserIntegrableStandalone.lean`](lean/TopologicalNoneqPhysics/CalogeroMoserIntegrableStandalone.lean) | 16 Mathlib4 / 20 Standalone | Calogero–Moser 3-body integrable $1/r^2$ Lax pair (`I1_err = 6.11e-15`, `I2_err = 3.60e-13`, cubic Moser invariant `I3_err = 1.50e-12` over 4,000 RK4 steps), honest non-integrable $1/r^3$ wall (energy conserved to `1.01e-12` yet Lax $I_3$ drifts `0.0938`, `6.24e10x` breakdown), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`PottsSpinModelTransferMathlib.lean`](lean/TopologicalNoneqPhysics/PottsSpinModelTransferMathlib.lean) + [`PottsSpinModelTransferStandalone.lean`](lean/TopologicalNoneqPhysics/PottsSpinModelTransferStandalone.lean) | 16 Mathlib4 / 20 Standalone | $q=3$ Potts 1D transfer matrix vs all $3^8 = 6,561$ spin configurations (`z_rel_err = 3.05e-14`), exact 2D Kramers–Wannier self-duality (`kw_err = 4.44e-16`), honest 1D no-phase-transition wall at $\beta_c$ ($\lambda_-/\lambda_+ = (\sqrt{3}-1)/2$ err `5.55e-17`, $\xi = 0.995$, $C(20) = 1.86e-9$), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GleasonFrameQuantumProbMathlib.lean`](lean/TopologicalNoneqPhysics/GleasonFrameQuantumProbMathlib.lean) + [`GleasonFrameQuantumProbStandalone.lean`](lean/TopologicalNoneqPhysics/GleasonFrameQuantumProbStandalone.lean) | 16 Mathlib4 / 21 Standalone | Gleason's Theorem ($d \ge 3$ unique Born density-matrix frame functions, exact trace-1 orthogonality), honest $d = 2$ non-Born frame-function counterexample wall ($f_6(\theta) = \cos^2(3\theta)$ satisfies $f(\theta)+f(\theta+\pi/2)=1$ to `3.78e-15` yet departs from any Born state by `sup_gap = 0.500`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`PainleveTranscendentIsoMathlib.lean`](lean/TopologicalNoneqPhysics/PainleveTranscendentIsoMathlib.lean) + [`PainleveTranscendentIsoStandalone.lean`](lean/TopologicalNoneqPhysics/PainleveTranscendentIsoStandalone.lean) | 16 Mathlib4 / 21 Standalone | Painlevé II transcendent & Hastings–McLeod threshold (Ablowitz–Segur $\alpha=0.5$ bounded `0.286`, $H'$ err `1.04e-9`; critical $\alpha=1$ matches $\sqrt{-x/2}$ to `0.014`), honest supercritical $\alpha=1.5$ movable simple-pole wall (`1013.2`, `3540x` blowup), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |
| [`ClebschGordanRacahSpinMathlib.lean`](lean/TopologicalNoneqPhysics/ClebschGordanRacahSpinMathlib.lean) + [`ClebschGordanRacahSpinStandalone.lean`](lean/TopologicalNoneqPhysics/ClebschGordanRacahSpinStandalone.lean) | 16 Mathlib4 / 20 Standalone | $SU(2)$ Clebsch–Gordan unitarity & Casimir diagonalization ($3\times 3 = 1+3+5$: `orth_err = 2.22e-16`, `casimir_err = 1.78e-15`, $\operatorname{Tr}(\mathbf{J}^2) = 36$ err `0.000e0`), honest triangle-forbidden $J = 3$ wall ($J(J+1) = 12$ exceeds max eigenvalue `6` by `6.0000`), `OOD AUC = 1.0000`, `10x10` + `8x8` + `6x6` SOS certs. |

---

## Reproducing All Checks

```bash
cd topological-and-nonequilibrium-physics
./verify.sh
```

Or individually:
- **Standalone Zero-Mathlib Lean 4 modules (Lean 4.36+):**
```bash
lean lean/TopologicalNoneqPhysics/TopologicalPhotonicsStandalone.lean
lean lean/TopologicalNoneqPhysics/IntegrableLaxTodaStandalone.lean
lean lean/TopologicalNoneqPhysics/FloquetBerryHolonomyStandalone.lean
lean lean/TopologicalNoneqPhysics/FokkerPlanckLangevinStandalone.lean
lean lean/TopologicalNoneqPhysics/GenericMetriplecticStandalone.lean
lean lean/TopologicalNoneqPhysics/LiePoissonNambuStandalone.lean
lean lean/TopologicalNoneqPhysics/StochasticThermoStandalone.lean
lean lean/TopologicalNoneqPhysics/MagneticLaplacianChiralStandalone.lean
lean lean/TopologicalNoneqPhysics/TemperleyLiebAnyonStandalone.lean
lean lean/TopologicalNoneqPhysics/KdvHirotaSolitonStandalone.lean
lean lean/TopologicalNoneqPhysics/KitaevMajoranaChainStandalone.lean
lean lean/TopologicalNoneqPhysics/QuantumWalkGroverStandalone.lean
lean lean/TopologicalNoneqPhysics/GaussAgmEllipticStandalone.lean
lean lean/TopologicalNoneqPhysics/AndersonLocalizationTransferStandalone.lean
lean lean/TopologicalNoneqPhysics/KeplerLrlSymplecticStandalone.lean
lean lean/TopologicalNoneqPhysics/NoetherSymmetryConservationStandalone.lean
lean lean/TopologicalNoneqPhysics/QuantumTunnelingTransferStandalone.lean
lean lean/TopologicalNoneqPhysics/CarnotClausiusThermoStandalone.lean
lean lean/TopologicalNoneqPhysics/LorentzMinkowskiBoostStandalone.lean
lean lean/TopologicalNoneqPhysics/TuringGrayScottDiffusionStandalone.lean
lean lean/TopologicalNoneqPhysics/HamiltonJacobiSymplecticStandalone.lean
lean lean/TopologicalNoneqPhysics/OnsagerReciprocalLinearRespStandalone.lean
lean lean/TopologicalNoneqPhysics/GronwallBellmanPeanoOdeStandalone.lean
lean lean/TopologicalNoneqPhysics/ChernSimonsBerryCurvatureStandalone.lean
lean lean/TopologicalNoneqPhysics/KramersEscapeArrheniusBarrierStandalone.lean
lean lean/TopologicalNoneqPhysics/FermiDiracSommerfeldGasStandalone.lean
lean lean/TopologicalNoneqPhysics/LandauerSzilardErasureBoundStandalone.lean
lean lean/TopologicalNoneqPhysics/TrotterSuzukiLieSplittingStandalone.lean
lean lean/TopologicalNoneqPhysics/LindbladGkslOpenQuantumStandalone.lean
lean lean/TopologicalNoneqPhysics/TsirelsonChshBellBoundStandalone.lean
lean lean/TopologicalNoneqPhysics/GinzburgLandauSymmetryBreakStandalone.lean
lean lean/TopologicalNoneqPhysics/KosterlitzThoulessVortexStandalone.lean
lean lean/TopologicalNoneqPhysics/StinespringKrausChannelStandalone.lean
lean lean/TopologicalNoneqPhysics/KestenPercolationBond2dStandalone.lean
lean lean/TopologicalNoneqPhysics/HaldaneChernInsulatorStandalone.lean
lean lean/TopologicalNoneqPhysics/CalogeroMoserIntegrableStandalone.lean
lean lean/TopologicalNoneqPhysics/PottsSpinModelTransferStandalone.lean
lean lean/TopologicalNoneqPhysics/GleasonFrameQuantumProbStandalone.lean
lean lean/TopologicalNoneqPhysics/PainleveTranscendentIsoStandalone.lean
lean lean/TopologicalNoneqPhysics/ClebschGordanRacahSpinStandalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Exact Scientific Scope & Detailed Dossiers

Full derivations, counterexample disproofs, Holiday active-discovery logs, and head-to-head Rust `-O` benchmark tables are documented in [`docs/`](docs/).
