# Continuous-Spectrum Koopman Operator Theory & Renormalization Physics — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers covering Christoffel–Darboux spectral measure projections, $G$-unitary measure-preserving `mpEDMD`, and exact `ResDMD` pseudospectrum certification across chaotic continuous-spectrum flows.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 88 Lean 4 modules.
- **Clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or constructive).
- **Zero external Rust crates** in all 44 numerical verifiers.

---

## Directory Structure

```text
koopman-chaos-and-renormalization-physics/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated kernel, axiom, hygiene & Rust verifier
├── lean/
│   ├── KoopmanChaosRG.lean
│   └── KoopmanChaosRG/
│   │   ├── KoopmanChaosMathlib.lean
│   │   ├── KoopmanChaosStandalone.lean
│   │   ├── RgCriticalMultigridMathlib.lean
│   │   ├── RgCriticalMultigridStandalone.lean
│   │   ├── SpinGlassTapOnsagerMathlib.lean
│   │   ├── SpinGlassTapOnsagerStandalone.lean
│   │   ├── Euler2DArakawaCascadeMathlib.lean
│   │   ├── Euler2DArakawaCascadeStandalone.lean
│   │   ├── BoseEinsteinCondensateMathlib.lean
│   │   ├── BoseEinsteinCondensateStandalone.lean
│   │   ├── WeylErgodicQmcMathlib.lean
│   │   ├── WeylErgodicQmcStandalone.lean
│   │   ├── LorenzLyapunovKaplanMathlib.lean
│   │   ├── LorenzLyapunovKaplanStandalone.lean
│   │   ├── IsingOnsagerTransferMathlib.lean
│   │   ├── IsingOnsagerTransferStandalone.lean
│   │   ├── LaplaceResonanceDampingMathlib.lean
│   │   ├── LaplaceResonanceDampingStandalone.lean
│   │   ├── BirkhoffErgodicMixingMathlib.lean
│   │   ├── BirkhoffErgodicMixingStandalone.lean
│   │   ├── FrobeniusPerronTransferMathlib.lean
│   │   ├── FrobeniusPerronTransferStandalone.lean
│   │   ├── KdvSolitonInverseScatteringMathlib.lean
│   │   ├── KdvSolitonInverseScatteringStandalone.lean
│   │   ├── LyapunovOseledetsBenettinMathlib.lean
│   │   ├── LyapunovOseledetsBenettinStandalone.lean
│   │   ├── FeigenbaumPeriodDoublingMathlib.lean
│   │   ├── FeigenbaumPeriodDoublingStandalone.lean
│   │   ├── KamTwistIrrationalToriMathlib.lean
│   │   ├── KamTwistIrrationalToriStandalone.lean
│   │   ├── PerronFrobeniusPrimitiveMixingMathlib.lean
│   │   ├── PerronFrobeniusPrimitiveMixingStandalone.lean
│   │   ├── NavierStokesEnstrophyCascadeMathlib.lean
│   │   ├── NavierStokesEnstrophyCascadeStandalone.lean
│   │   ├── PoincareBendixsonLimitCycleMathlib.lean
│   │   ├── PoincareBendixsonLimitCycleStandalone.lean
│   │   ├── ArnoldCatErgodicMixingMathlib.lean
│   │   ├── ArnoldCatErgodicMixingStandalone.lean
│   │   ├── VanDerPolRelaxationOscillatorMathlib.lean
│   │   ├── VanDerPolRelaxationOscillatorStandalone.lean
│   │   ├── FloquetMathieuParametricResMathlib.lean
│   │   ├── FloquetMathieuParametricResStandalone.lean
│   │   ├── LogisticBifurcationSharkovskyMathlib.lean
│   │   ├── LogisticBifurcationSharkovskyStandalone.lean
│   │   ├── DuffingHomoclinicMelnikovMathlib.lean
│   │   ├── DuffingHomoclinicMelnikovStandalone.lean
│   │   ├── HenonMapStrangeAttractorMathlib.lean
│   │   ├── HenonMapStrangeAttractorStandalone.lean
│   │   ├── LaplaceBeltramiHeatKernelMathlib.lean
│   │   ├── LaplaceBeltramiHeatKernelStandalone.lean
│   │   ├── BirkhoffPoincareRecurrenceShiftMathlib.lean
│   │   ├── BirkhoffPoincareRecurrenceShiftStandalone.lean
│   │   ├── KuramotoPhaseSyncOrderMathlib.lean
│   │   ├── KuramotoPhaseSyncOrderStandalone.lean
│   │   ├── KuboGreenLinearResponseMathlib.lean
│   │   ├── KuboGreenLinearResponseStandalone.lean
│   │   ├── RosslerSpiralChaosMathlib.lean
│   │   ├── RosslerSpiralChaosStandalone.lean
│   │   ├── TakensDelayEmbeddingMathlib.lean
│   │   ├── TakensDelayEmbeddingStandalone.lean
│   │   ├── HofstadterButterflyHarperMathlib.lean
│   │   ├── HofstadterButterflyHarperStandalone.lean
│   │   ├── NekhoroshevExponentialStabMathlib.lean
│   │   ├── NekhoroshevExponentialStabStandalone.lean
│   │   ├── RuelleZetaSymbolicDynMathlib.lean
│   │   ├── RuelleZetaSymbolicDynStandalone.lean
│   │   ├── AnosovCatMapMixingMathlib.lean
│   │   ├── AnosovCatMapMixingStandalone.lean
│   │   ├── PesinEntropyLyapunovSrbMathlib.lean
│   │   ├── PesinEntropyLyapunovSrbStandalone.lean
│   │   ├── BetheAnsatzXxzSpinMathlib.lean
│   │   ├── BetheAnsatzXxzSpinStandalone.lean
│   │   ├── TodaLatticeIntegrableMathlib.lean
│   │   ├── TodaLatticeIntegrableStandalone.lean
│   │   ├── SharkovskiiPeriod3ChaosMathlib.lean
│   │   ├── SharkovskiiPeriod3ChaosStandalone.lean
│   │   ├── ErgodicBirkhoffRotMathlib.lean
│   │   ├── ErgodicBirkhoffRotStandalone.lean
│   │   ├── KacRecurrenceReturnMathlib.lean
│   │   ├── KacRecurrenceReturnStandalone.lean
│   │   ├── KingmanSubadditiveMathlib.lean
│   │   ├── KingmanSubadditiveStandalone.lean
│   │   ├── BirkhoffSmaleHorseshoeMathlib.lean
│   │   ├── BirkhoffSmaleHorseshoeStandalone.lean
│   │   ├── KrylovBogoliubovMeasureMathlib.lean
│   │   ├── KrylovBogoliubovMeasureStandalone.lean
│   │   ├── LiouvilleHamiltonianFlowMathlib.lean
│   │   ├── LiouvilleHamiltonianFlowStandalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`koopman_chaos_rg_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── koopman_chaos_verifier.rs
│   │       ├── rg_critical_multigrid_verifier.rs
│   │       ├── spin_glass_tap_onsager_verifier.rs
│   │       ├── euler_2d_arakawa_verifier.rs
│   │       ├── bose_einstein_condensate_verifier.rs
│   │       ├── weyl_ergodic_qmc_verifier.rs
│   │       ├── lorenz_lyapunov_kaplan_verifier.rs
│   │       ├── ising_onsager_transfer_verifier.rs
│   │       ├── laplace_resonance_damping_verifier.rs
│   │       ├── birkhoff_ergodic_mixing_verifier.rs
│   │       ├── frobenius_perron_transfer_verifier.rs
│   │       ├── kdv_soliton_inverse_scattering_verifier.rs
│   │       ├── lyapunov_oseledets_benettin_verifier.rs
│   │       ├── feigenbaum_period_doubling_verifier.rs
│   │       ├── kam_twist_irrational_tori_verifier.rs
│   │       ├── perron_frobenius_primitive_verifier.rs
│   │       ├── navier_stokes_enstrophy_cascade_verifier.rs
│   │       ├── poincare_bendixson_cycle_verifier.rs
│   │       ├── arnold_cat_mixing_verifier.rs
│   │       ├── van_der_pol_relaxation_verifier.rs
│   │       ├── floquet_mathieu_resonance_verifier.rs
│   │       ├── sharkovsky_period3_verifier.rs
│   │       ├── duffing_homoclinic_melnikov_verifier.rs
│   │       ├── henon_attractor_dissipative_verifier.rs
│   │       ├── heat_kernel_weyl_asymptotics_verifier.rs
│   │       ├── poincare_recurrence_circle_verifier.rs
│   │       ├── kuramoto_phase_sync_verifier.rs
│   │       ├── kubo_green_linear_response_verifier.rs
│   │       ├── rossler_spiral_chaos_verifier.rs
│   │       ├── takens_delay_embedding_verifier.rs
│   │       ├── hofstadter_butterfly_harper_verifier.rs
│   │       ├── nekhoroshev_exponential_stab_verifier.rs
│   │       ├── ruelle_zeta_symbolic_dyn_verifier.rs
│   │       ├── anosov_cat_map_mixing_verifier.rs
│   │       ├── pesin_entropy_lyapunov_srb_verifier.rs
│   │       ├── bethe_ansatz_xxz_spin_verifier.rs
│   │       ├── toda_lattice_integrable_verifier.rs
│   │       ├── sharkovskii_period3_chaos_verifier.rs
│   │       ├── ergodic_birkhoff_rot_verifier.rs
│   │       ├── kac_recurrence_return_verifier.rs
│   │       ├── kingman_subadditive_verifier.rs
│   │       ├── birkhoff_smale_horseshoe_verifier.rs
│   │       ├── krylov_bogoliubov_measure_verifier.rs
│   │       ├── liouville_hamiltonian_flow_verifier.rs
│   └── results/
│   │       ├── koopman_chaos_audit.json
│   │       ├── rg_critical_multigrid_audit.json
│   │       ├── spin_glass_tap_onsager_audit.json
│   │       ├── euler_2d_arakawa_audit.json
│   │       ├── bose_einstein_condensate_audit.json
│   │       ├── weyl_ergodic_qmc_audit.json
│   │       ├── lorenz_lyapunov_kaplan_audit.json
│   │       ├── ising_onsager_transfer_audit.json
│   │       ├── laplace_resonance_damping_audit.json
│   │       ├── birkhoff_ergodic_mixing_audit.json
│   │       ├── frobenius_perron_transfer_audit.json
│   │       ├── kdv_soliton_inverse_scattering_audit.json
│   │       ├── lyapunov_oseledets_benettin_audit.json
│   │       ├── feigenbaum_period_doubling_audit.json
│   │       ├── kam_twist_irrational_tori_audit.json
│   │       ├── perron_frobenius_primitive_audit.json
│   │       ├── navier_stokes_enstrophy_cascade_audit.json
│   │       ├── poincare_bendixson_cycle_audit.json
│   │       ├── arnold_cat_mixing_audit.json
│   │       ├── van_der_pol_relaxation_audit.json
│   │       ├── floquet_mathieu_resonance_audit.json
│   │       ├── sharkovsky_period3_audit.json
│   │       ├── duffing_homoclinic_melnikov_audit.json
│   │       ├── henon_attractor_dissipative_audit.json
│   │       ├── heat_kernel_weyl_asymptotics_audit.json
│   │       ├── poincare_recurrence_circle_audit.json
│   │       ├── kuramoto_phase_sync_audit.json
│   │       ├── kubo_green_linear_response_audit.json
│   │       ├── rossler_spiral_chaos_audit.json
│   │       ├── takens_delay_embedding_audit.json
│   │       ├── hofstadter_butterfly_harper_audit.json
│   │       ├── nekhoroshev_exponential_stab_audit.json
│   │       ├── ruelle_zeta_symbolic_dyn_audit.json
│   │       ├── anosov_cat_map_mixing_audit.json
│   │       ├── pesin_entropy_lyapunov_srb_audit.json
│   │       ├── bethe_ansatz_xxz_spin_audit.json
│   │       ├── toda_lattice_integrable_audit.json
│   │       ├── sharkovskii_period3_chaos_audit.json
│   │       ├── ergodic_birkhoff_rot_audit.json
│   │       ├── kac_recurrence_return_audit.json
│   │       ├── kingman_subadditive_audit.json
│   │       ├── birkhoff_smale_horseshoe_audit.json
│   │       ├── krylov_bogoliubov_measure_audit.json
│   │       ├── liouville_hamiltonian_flow_audit.json
└── docs/
│   ├── KOOPMAN_CHRISTOFFEL_CHAOS_SPEC.md
│   ├── RG_CRITICAL_MULTIGRID_SPEC.md
│   ├── SPIN_GLASS_TAP_ONSAGER_SPEC.md
│   ├── EULER_2D_ARAKAWA_CASCADE_SPEC.md
│   ├── BOSE_EINSTEIN_CONDENSATE_SPEC.md
│   ├── WEYL_ERGODIC_QMC_SPEC.md
│   ├── LORENZ_LYAPUNOV_KAPLAN_SPEC.md
│   ├── ISING_ONSAGER_TRANSFER_SPEC.md
│   ├── LAPLACE_RESONANCE_DAMPING_SPEC.md
│   ├── BIRKHOFF_ERGODIC_MIXING_SPEC.md
│   ├── FROBENIUS_PERRON_TRANSFER_SPEC.md
│   ├── KDV_SOLITON_INVERSE_SCATTERING_SPEC.md
│   ├── LYAPUNOV_OSELEDETS_BENETTIN_SPEC.md
│   ├── FEIGENBAUM_PERIOD_DOUBLING_SPEC.md
│   ├── KAM_TWIST_IRRATIONAL_TORI_SPEC.md
│   ├── PERRON_FROBENIUS_PRIMITIVE_SPEC.md
│   ├── NAVIER_STOKES_ENSTROPHY_CASCADE_SPEC.md
│   ├── POINCARE_BENDIXSON_LIMIT_CYCLE_SPEC.md
│   ├── ARNOLD_CAT_ERGODIC_MIXING_SPEC.md
│   ├── VAN_DER_POL_RELAXATION_OSCILLATOR_SPEC.md
│   ├── FLOQUET_MATHIEU_PARAMETRIC_RES_SPEC.md
│   ├── LOGISTIC_BIFURCATION_SHARKOVSKY_SPEC.md
│   ├── DUFFING_HOMOCLINIC_MELNIKOV_SPEC.md
│   ├── HENON_MAP_STRANGE_ATTRACTOR_SPEC.md
│   ├── LAPLACE_BELTRAMI_HEAT_KERNEL_SPEC.md
│   ├── BIRKHOFF_POINCARE_RECURRENCE_SHIFT_SPEC.md
│   ├── KURAMOTO_PHASE_SYNC_ORDER_SPEC.md
│   ├── KUBO_GREEN_LINEAR_RESPONSE_SPEC.md
│   ├── ROSSLER_SPIRAL_CHAOS_SPEC.md
│   ├── TAKENS_DELAY_EMBEDDING_SPEC.md
│   ├── HOFSTADTER_BUTTERFLY_HARPER_SPEC.md
│   ├── NEKHOROSHEV_EXPONENTIAL_STAB_SPEC.md
│   ├── RUELLE_ZETA_SYMBOLIC_DYN_SPEC.md
│   ├── ANOSOV_CAT_MAP_MIXING_SPEC.md
│   ├── PESIN_ENTROPY_LYAPUNOV_SRB_SPEC.md
│   ├── BETHE_ANSATZ_XXZ_SPIN_SPEC.md
│   ├── TODA_LATTICE_INTEGRABLE_SPEC.md
│   ├── SHARKOVSKII_PERIOD3_CHAOS_SPEC.md
│   ├── ERGODIC_BIRKHOFF_ROT_SPEC.md
│   ├── KAC_RECURRENCE_RETURN_SPEC.md
│   ├── KINGMAN_SUBADDITIVE_SPEC.md
│   ├── BIRKHOFF_SMALE_HORSESHOE_SPEC.md
│   ├── KRYLOV_BOGOLIUBOV_MEASURE_SPEC.md
│   ├── LIOUVILLE_HAMILTONIAN_FLOW_SPEC.md
```

---

## Formal Lean 4 Modules (410 Mathlib4 + 524 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Scope & Numerical Verification |
| :--- | :--- | :--- |
| [`KoopmanChaosMathlib.lean`](lean/KoopmanChaosRG/KoopmanChaosMathlib.lean) + [`KoopmanChaosStandalone.lean`](lean/KoopmanChaosRG/KoopmanChaosStandalone.lean) | 26 Mathlib4 / 24 Standalone | `CD-mpEDMD` + `ResDMD` unitary chaotic Koopman (`5.29e11x` tighter Duffing & `1.92e11x` tighter Chirikov 1,000-step energy conservation vs naive EDMD), Greene KAM breakup cusp (`K_c = 0.9716`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`RgCriticalMultigridMathlib.lean`](lean/KoopmanChaosRG/RgCriticalMultigridMathlib.lean) + [`RgCriticalMultigridStandalone.lean`](lean/KoopmanChaosRG/RgCriticalMultigridStandalone.lean) | 25 Mathlib4 / 24 Standalone | Zero-fill-in algebraic Galerkin block-spin RG multigrid collapsing critical dynamical exponent from `z=2` (Jacobi) / `z=0.915` (CG) to exact `z=0.000` (`7` iters across `L=16..64` at `m^2=1e-6`, `28.4x` fewer iters, `2.81e-15` Galerkin err), Wilson–Fisher & 2D Migdal–Kadanoff RG, `10x10` + `8x8` + `6x6` SOS certs. |
| [`SpinGlassTapOnsagerMathlib.lean`](lean/KoopmanChaosRG/SpinGlassTapOnsagerMathlib.lean) + [`SpinGlassTapOnsagerStandalone.lean`](lean/KoopmanChaosRG/SpinGlassTapOnsagerStandalone.lean) | 12 Mathlib4 / 20 Standalone | Sherrington–Kirkpatrick spin-glass TAP + Onsager cavity reaction vs exact $2^{14} = 16{,}384$-state Boltzmann enumeration (`26.77x` more accurate than Naive MF at $\beta=0.70$, `17.03x` at $\beta=0.90$), exact de Almeida–Thouless (`AT`) RSB instability boundary (`AT = 2.7693 > 1` at $\beta=1.80$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`Euler2DArakawaCascadeMathlib.lean`](lean/KoopmanChaosRG/Euler2DArakawaCascadeMathlib.lean) + [`Euler2DArakawaCascadeStandalone.lean`](lean/KoopmanChaosRG/Euler2DArakawaCascadeStandalone.lean) | 16 Mathlib4 / 19 Standalone | 2D Incompressible Euler Arakawa Jacobian conserving discrete energy (`8.88e-16`) & enstrophy (`2.78e-15` = `1.12e15x` cleaner than naive), exact `2:1` Fjørtoft inverse-energy / forward-enstrophy dual cascade, 3D vortex-stretching `2,981x` blowup wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`BoseEinsteinCondensateMathlib.lean`](lean/KoopmanChaosRG/BoseEinsteinCondensateMathlib.lean) + [`BoseEinsteinCondensateStandalone.lean`](lean/KoopmanChaosRG/BoseEinsteinCondensateStandalone.lean) | 9 Mathlib4 / 13 Standalone | 3D Bose–Einstein Condensation (`BEC`) exact polylogarithm $\mathrm{Li}_{3/2}(1) = \zeta(3/2) = 2.612375$ (`err = 8.88e-16`), macroscopic ground-state condensate fraction $1 - (T/T_c)^{3/2}$ (`7/8` at $T = T_c/4$), 2D Mermin–Wagner $\mathrm{Li}_1(z) = -\ln(1-z) \to +\infty$ no-BEC wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`WeylErgodicQmcMathlib.lean`](lean/KoopmanChaosRG/WeylErgodicQmcMathlib.lean) + [`WeylErgodicQmcStandalone.lean`](lean/KoopmanChaosRG/WeylErgodicQmcStandalone.lean) | 11 Mathlib4 / 11 Standalone | Weyl equidistribution & golden-ratio Kronecker QMC (`15.6x` lower star discrepancy & `9.0x` sharper quadrature of $e^x$ than Monte Carlo at `N=4096`, satisfying Koksma–Hlawka `2.226e-4 <= 1.032e-3`), rational rotation $\alpha = 3/7$ periodic trap wall (`238x` worse discrepancy `0.1430 >= 1/7`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LorenzLyapunovKaplanMathlib.lean`](lean/KoopmanChaosRG/LorenzLyapunovKaplanMathlib.lean) + [`LorenzLyapunovKaplanStandalone.lean`](lean/KoopmanChaosRG/LorenzLyapunovKaplanStandalone.lean) | 11 Mathlib4 / 13 Standalone | Lorenz-63 strange attractor ($\rho = 28$): Lyapunov spectrum `(+0.91371, -0.01172, -14.56865)`, Liouville contraction sum `-13.666660` vs `-41/3` (`err = 6.21e-6`), Kaplan–Yorke fractal dimension $D_{\mathrm{KY}} = 2.06191 \in (2, 3)$, `2.42e7x` butterfly divergence, subcritical $\rho = 15 < 470/19$ control (`lam_max = -0.35890`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`IsingOnsagerTransferMathlib.lean`](lean/KoopmanChaosRG/IsingOnsagerTransferMathlib.lean) + [`IsingOnsagerTransferStandalone.lean`](lean/KoopmanChaosRG/IsingOnsagerTransferStandalone.lean) | 7 Mathlib4 / 9 Standalone | 1D Ising $N=16$ (`65,536` states vs $2\times 2$ transfer matrix: $Z$ rel err `8.69e-13`), Onsager 2D critical point ($K_c = 0.440687, T_c = 2.269185$, err `1.11e-16` vs Mean-Field `+76.27%`), 1D no-phase-transition wall ($\tanh(2) = 0.964028 < 1, \xi = 27.30$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LaplaceResonanceDampingMathlib.lean`](lean/KoopmanChaosRG/LaplaceResonanceDampingMathlib.lean) + [`LaplaceResonanceDampingStandalone.lean`](lean/KoopmanChaosRG/LaplaceResonanceDampingStandalone.lean) | 6 Mathlib4 / 12 Standalone | Driven damped oscillator Laplace transfer resonance ($\zeta = 0.1$: $\lvert H(i) \rvert = 5.0$, RK4 steady err `2.739e-5`, peak `5.025189` err `0.000e0`; critical damping `736.6x` tighter at `t = 10` with zero overshoot), undamped $\zeta = 0$ secular blowup wall (`62.0484` = `12.41x` damped), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BirkhoffErgodicMixingMathlib.lean`](lean/KoopmanChaosRG/BirkhoffErgodicMixingMathlib.lean) + [`BirkhoffErgodicMixingStandalone.lean`](lean/KoopmanChaosRG/BirkhoffErgodicMixingStandalone.lean) | 9 Mathlib4 / 12 Standalone | Birkhoff ergodic theorem & Weyl golden-ratio equidistribution (`N = 50,000`: `birkhoff_err = 6.096e-6`, `weyl_k1 = 1.738e-5`, `max_bin_err = 2.000e-5`), rational $\alpha = 1/5$ periodic non-ergodic wall (`time_avg = 1.000` vs `space_avg = 0`, gap `1.000` = `>160,000x` worse), `10x10` + `8x8` + `6x6` SOS certs. |
| [`FrobeniusPerronTransferMathlib.lean`](lean/KoopmanChaosRG/FrobeniusPerronTransferMathlib.lean) + [`FrobeniusPerronTransferStandalone.lean`](lean/KoopmanChaosRG/FrobeniusPerronTransferStandalone.lean) | 8 Mathlib4 / 11 Standalone | Logistic map $r = 4$ Ulam–von Neumann conjugacy (`max_conj_err = 7.216e-16`), exact Frobenius–Perron arcsine invariant density ($E[x] = 0.5004$, $E[x^2] = 0.3753$, Lyapunov $\ln 2$ err `8.271e-6`), period-3 window collapse wall ($r = 3.835$: $\lambda = -0.3096 < 0$, return err `0.000e0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KdvSolitonInverseScatteringMathlib.lean`](lean/KoopmanChaosRG/KdvSolitonInverseScatteringMathlib.lean) + [`KdvSolitonInverseScatteringStandalone.lean`](lean/KoopmanChaosRG/KdvSolitonInverseScatteringStandalone.lean) | 8 Mathlib4 / 14 Standalone | KdV inverse-scattering soliton amplitude-speed lock ($c = 4\kappa^2$, exact $\operatorname{sech}^2$ profile, mass/momentum/Hamiltonian Miura invariants to `1.51e-10`), dispersionless Burgers shock-steepening finite-time blowup wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`LyapunovOseledetsBenettinMathlib.lean`](lean/KoopmanChaosRG/LyapunovOseledetsBenettinMathlib.lean) + [`LyapunovOseledetsBenettinStandalone.lean`](lean/KoopmanChaosRG/LyapunovOseledetsBenettinStandalone.lean) | 7 Mathlib4 / 13 Standalone | Oseledets multiplicative ergodic spectrum & Benettin QR Lyapunov exponents on Arnold Cat (`sum_err = 0.000e0`) & Hénon attractor (`sum_err = 5.773e-15`, Kaplan–Yorke $D_{\mathrm{KY}} = 1.257632$), naive $J^{40}$ rank-1 collapse wall (`align_gap = 1.11e-16`, `det = 0.0`, `err = 1.0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`FeigenbaumPeriodDoublingMathlib.lean`](lean/KoopmanChaosRG/FeigenbaumPeriodDoublingMathlib.lean) + [`FeigenbaumPeriodDoublingStandalone.lean`](lean/KoopmanChaosRG/FeigenbaumPeriodDoublingStandalone.lean) | 6 Mathlib4 / 8 Standalone | Logistic-map Feigenbaum period-doubling cascade ($r_{s2} = 1 + \sqrt{5}$ err `0.000e0`, $r_{s16}$ res `1.33e-15`, $\delta_3 = 4.662960$, Singer Schwarzian $< -7.407$), piecewise-linear tent-map wall ($S T = 0$, $\lvert T' \rvert^2 = 2.25$, immediate chaos $\lambda = \ln 1.5$ with zero doubling cascade), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KamTwistIrrationalToriMathlib.lean`](lean/KoopmanChaosRG/KamTwistIrrationalToriMathlib.lean) + [`KamTwistIrrationalToriStandalone.lean`](lean/KoopmanChaosRG/KamTwistIrrationalToriStandalone.lean) | 5 Mathlib4 / 7 Standalone | Chirikov standard map symplectic area preservation (`det_err = 1.11e-16`) & golden-mean KAM torus confinement below Greene $K_c$ ($K = 0.5$: `max_dev = 0.371`), supercritical resonance-overlap chaos wall ($K = 3.0$: RMS spread `165.21`, `445.36x` wider), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PerronFrobeniusPrimitiveMixingMathlib.lean`](lean/KoopmanChaosRG/PerronFrobeniusPrimitiveMixingMathlib.lean) + [`PerronFrobeniusPrimitiveMixingStandalone.lean`](lean/KoopmanChaosRG/PerronFrobeniusPrimitiveMixingStandalone.lean) | 13 Mathlib4 / 14 Standalone | Perron–Frobenius primitive Markov mixing ($P^2 \ge 1/4 > 0$, TV err at $k = 40$ is `6.063e-13`) & sharp Wielandt exponent $(3 - 1)^2 + 1 = 5$ ($1$ zero in $W^4$, $W^5 \ge 1$), imprimitive 3-cycle $C_3$ oscillation wall (TV frozen at `2/3`, `1.10e12x` worse), `10x10` + `8x8` + `6x6` SOS certs. |
| [`NavierStokesEnstrophyCascadeMathlib.lean`](lean/KoopmanChaosRG/NavierStokesEnstrophyCascadeMathlib.lean) + [`NavierStokesEnstrophyCascadeStandalone.lean`](lean/KoopmanChaosRG/NavierStokesEnstrophyCascadeStandalone.lean) | 7 Mathlib4 / 10 Standalone | 2D incompressible viscous Navier–Stokes Taylor–Green vortex (`div_err = 0.000e0`, exact dissipation $dE/dt = -2\nu Z$ err `6.245e-16` across $64^2$ grid), 3D vortex-stretching finite-time blowup wall ($\dot{\Omega} = \Omega^2$: `100.0` at $t = 0.99$, `148.59x` above 2D decay), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PoincareBendixsonLimitCycleMathlib.lean`](lean/KoopmanChaosRG/PoincareBendixsonLimitCycleMathlib.lean) + [`PoincareBendixsonLimitCycleStandalone.lean`](lean/KoopmanChaosRG/PoincareBendixsonLimitCycleStandalone.lean) | 9 Mathlib4 / 10 Standalone | Poincaré–Bendixson trapping annulus ($\dot{r}(1)=+3, \dot{r}(3)=-15$) & Stuart–Landau limit cycle ($r^\ast=2$, RK4 err $\le 3.55\text{e-}15$, Floquet $e^{-8}$ err `1.75e-9`), 3D Lorenz chaotic escape wall ($\nabla\cdot F = -41/3 < 0$ yet $\lambda_{\max} = 0.849 > 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`ArnoldCatErgodicMixingMathlib.lean`](lean/KoopmanChaosRG/ArnoldCatErgodicMixingMathlib.lean) + [`ArnoldCatErgodicMixingStandalone.lean`](lean/KoopmanChaosRG/ArnoldCatErgodicMixingStandalone.lean) | 14 Mathlib4 / 15 Standalone | Arnold Cat Map $SL(2,\mathbb{Z})$ hyperbolic mixing ($\lambda_+ = \varphi^2$, $h_{\mathrm{KS}} = 2\ln\varphi$, exact Lucas periodic orbits $L_{2n}-2$, Fourier mixing tail `1.65e-16`), discrete pixel-torus Dyson–Falk recurrence wall ($\Pi(10)=30, \Pi(12)=12, \Pi(100)=150$, `0` mismatch), `10x10` + `8x8` + `6x6` SOS certs. |
| [`VanDerPolRelaxationOscillatorMathlib.lean`](lean/KoopmanChaosRG/VanDerPolRelaxationOscillatorMathlib.lean) + [`VanDerPolRelaxationOscillatorStandalone.lean`](lean/KoopmanChaosRG/VanDerPolRelaxationOscillatorStandalone.lean) | 6 Mathlib4 / 11 Standalone | van der Pol self-sustained limit cycle & Liénard zero-cycle-work balance (weak $\mu=0.05$ Krylov–Bogoliubov period err `6.08e-8`, strong $\mu=2.0$ work `2.96e-7`), stiff relaxation ($\mu=20$, $\lambda=-60$, coarse RK4 $\Delta t = 0.1$ blowup vs fine $\Delta t = 10^{-3}$) wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`FloquetMathieuParametricResMathlib.lean`](lean/KoopmanChaosRG/FloquetMathieuParametricResMathlib.lean) + [`FloquetMathieuParametricResStandalone.lean`](lean/KoopmanChaosRG/FloquetMathieuParametricResStandalone.lean) | 4 Mathlib4 / 7 Standalone | Floquet–Mathieu parametric resonance & $SL(2,\mathbb{R})$ monodromy Liouville conservation (`det err <= 3.78e-15`, stable $\lvert \Delta\rvert=1.247<2$ vs $1:2$ tongue $\Delta=-2.154<-2$, $\gamma=0.1241 \approx \varepsilon/4$), time-averaged stability wall (`35.83x` 10-period parametric explosion missed), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LogisticBifurcationSharkovskyMathlib.lean`](lean/KoopmanChaosRG/LogisticBifurcationSharkovskyMathlib.lean) + [`LogisticBifurcationSharkovskyStandalone.lean`](lean/KoopmanChaosRG/LogisticBifurcationSharkovskyStandalone.lean) | 3 Mathlib4 / 7 Standalone | Li–Yorke / Sharkovsky period-3 chaos ($r=3.83 > 1+\sqrt{8}$ stable cycle $\lvert \text{mult}\rvert=0.330<1$, err `0.000e0`) & Ulam–von Neumann $r=4$ conjugacy ($\sin^2(k\pi/7)$ err `2.22e-16`, $\lambda = \ln 2$ err `1.31e-6`), sub-critical $r=3.2 < r_c$ non-existence wall ($\min\rvertf^3(x)-x\rvert = 0.052 > 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`DuffingHomoclinicMelnikovMathlib.lean`](lean/KoopmanChaosRG/DuffingHomoclinicMelnikovMathlib.lean) + [`DuffingHomoclinicMelnikovStandalone.lean`](lean/KoopmanChaosRG/DuffingHomoclinicMelnikovStandalone.lean) | 6 Mathlib4 / 8 Standalone | Duffing double-well homoclinic separatrix ($H(x_0,v_0) \equiv 0$ err `2.22e-16`), Melnikov damping ($4/3$ err `1.11e-15`) & forcing ($\sqrt{2}\pi\,\mathrm{sech}(\pi/2)$ err `4.44e-16`) integrals & Smale horseshoe threshold $\gamma_c = 0.3765$, sub-threshold $\gamma=0.2 < \gamma_c$ wall ($\max M(t_0) = -0.313 < 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HenonMapStrangeAttractorMathlib.lean`](lean/KoopmanChaosRG/HenonMapStrangeAttractorMathlib.lean) + [`HenonMapStrangeAttractorStandalone.lean`](lean/KoopmanChaosRG/HenonMapStrangeAttractorStandalone.lean) | 5 Mathlib4 / 9 Standalone | Hénon 2D dissipative diffeomorphism ($a=1.4, b=0.3$, `det J = -0.3` err `0.000e0`, exact inverse `5.27e-16`, Liouville sum $\lambda_1+\lambda_2 = \ln 0.3$ err `6.88e-15`, $D_{\mathrm{KY}} = 1.258$), basin-escape (`|x_5| > 1e12` from $(2,0)$) & conservative $b=1$ walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`LaplaceBeltramiHeatKernelMathlib.lean`](lean/KoopmanChaosRG/LaplaceBeltramiHeatKernelMathlib.lean) + [`LaplaceBeltramiHeatKernelStandalone.lean`](lean/KoopmanChaosRG/LaplaceBeltramiHeatKernelStandalone.lean) | 4 Mathlib4 / 7 Standalone | 2D torus Laplace–Beltrami heat-kernel trace $Z(t)$, Jacobi–Poisson modular inversion & Weyl short-time law ($t \to 0^+$ err `< 1e-12`, Weyl counting `N(10000) = 31417` vs $10000\pi$, rel err `3.42e-5`), long-time zero-mode topological floor wall ($Z(10) = 1.000182 \ge b_0 = 1$ vs Weyl `0.314159`, `68.6%` breakdown), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BirkhoffPoincareRecurrenceShiftMathlib.lean`](lean/KoopmanChaosRG/BirkhoffPoincareRecurrenceShiftMathlib.lean) + [`BirkhoffPoincareRecurrenceShiftStandalone.lean`](lean/KoopmanChaosRG/BirkhoffPoincareRecurrenceShiftStandalone.lean) | 9 Mathlib4 / 18 Standalone | Golden irrational circle rotation Weyl equidistribution ($N=10^5$ Fourier means `< 1.02e-5`), Kac exact return-time lemma ($\bar{\tau} = 5.00002$ vs $1/0.2 = 5.0$, err `2.00e-5`, Fibonacci `max_gap = 8`), rational $\alpha=2/5$ non-ergodic splitting wall (`freq = 0.20` vs `0.00`, split `0.20`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KuramotoPhaseSyncOrderMathlib.lean`](lean/KoopmanChaosRG/KuramotoPhaseSyncOrderMathlib.lean) + [`KuramotoPhaseSyncOrderStandalone.lean`](lean/KoopmanChaosRG/KuramotoPhaseSyncOrderStandalone.lean) | 9 Mathlib4 / 15 Standalone | Kuramoto $N=512$ Lorentzian oscillator synchronization ($K_c=2.0$, Ott–Antonsen supercritical $r(4)=0.7074$ err `2.48e-4`, $r(8)=0.8668$ err `8.10e-4`, $U(1)$ gauge err `4.44e-16`), subcritical $K=0.5 < K_c$ incoherent collapse wall (`r_sub = 0.0144`, `sync_drop = 0.693`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KuboGreenLinearResponseMathlib.lean`](lean/KoopmanChaosRG/KuboGreenLinearResponseMathlib.lean) + [`KuboGreenLinearResponseStandalone.lean`](lean/KoopmanChaosRG/KuboGreenLinearResponseStandalone.lean) | 6 Mathlib4 / 15 Standalone | Green–Kubo diffusion integral & Einstein–Smoluchowski FDT ($D = k_B T/(m\gamma) = 0.5$ err `2.15e-13`) & Lorentzian Wiener–Khinchin PSD Parseval sum rule ($S_v(0) = 2D$, var err `7.99e-14`), undamped ballistic ($\gamma = 0$) linear divergence wall (`D(10) = 20, D(100) = 200`, `400x` damped $D$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`RosslerSpiralChaosMathlib.lean`](lean/KoopmanChaosRG/RosslerSpiralChaosMathlib.lean) + [`RosslerSpiralChaosStandalone.lean`](lean/KoopmanChaosRG/RosslerSpiralChaosStandalone.lean) | 7 Mathlib4 / 10 Standalone | Rössler 3D dissipative strange attractor ($c=5.7$: fixed-point residual `7.49e-16`, inner divergence `-5.493 < 0`, chaotic perturbation amplification `1.42e6x` over $T=160$), sub-chaotic limit-cycle wall ($c=2.0$: separation stays `9.16e-7`, `1.55e6x` smaller than chaos), `10x10` + `8x8` + `6x6` SOS certs. |
| [`TakensDelayEmbeddingMathlib.lean`](lean/KoopmanChaosRG/TakensDelayEmbeddingMathlib.lean) + [`TakensDelayEmbeddingStandalone.lean`](lean/KoopmanChaosRG/TakensDelayEmbeddingStandalone.lean) | 8 Mathlib4 / 13 Standalone | Takens delay-coordinate embedding ($S^1$ in $\mathbb{R}^3$: `min_bilip = 0.8405`, FNN drops `88.61% -> 0.00%` from $m=1 \to 3$; quasi-periodic $T^2$ in $\mathbb{R}^5$ `min_gram_det = 1.644`), resonant delay $\tau = T/2 = \pi$ self-folding wall (`wall_dist = 9.16e-16` vs chord `2.000`, `wall_spd = 7.50e-32`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HofstadterButterflyHarperMathlib.lean`](lean/KoopmanChaosRG/HofstadterButterflyHarperMathlib.lean) + [`HofstadterButterflyHarperStandalone.lean`](lean/KoopmanChaosRG/HofstadterButterflyHarperStandalone.lean) | 8 Mathlib4 / 10 Standalone | Hofstadter butterfly & Harper–Aubry–André operator (Chambers Bloch determinant identities for $q=3, 4$ err `<= 2.67e-15`, exact $E=0$ Dirac node `0.000e0`), supercritical Aubry–André localization wall on Fibonacci $N=55$ ring ($\lambda=0.2 \to 2.5$ surges IPR `33.77x` from `0.0280` to `0.9461`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`NekhoroshevExponentialStabMathlib.lean`](lean/KoopmanChaosRG/NekhoroshevExponentialStabMathlib.lean) + [`NekhoroshevExponentialStabStandalone.lean`](lean/KoopmanChaosRG/NekhoroshevExponentialStabStandalone.lean) | 6 Mathlib4 / 11 Standalone | Nekhoroshev steep convex Hamiltonian stability ($\varepsilon=0.05, T=80$: Störmer–Verlet conserves $I_1+I_2$ to `2.13e-14`, traps action at exact $\sqrt{0.05}=0.2236068$ err `9.40e-9`), non-steep hyperbolic $H_{\mathrm{hyp}}$ secular runaway wall ($\Delta I_1 = \varepsilon T = 4.0000$ err `4.88e-12`, `17.89x` steep ceiling), `10x10` + `8x8` + `6x6` SOS certs. |
| [`RuelleZetaSymbolicDynMathlib.lean`](lean/KoopmanChaosRG/RuelleZetaSymbolicDynMathlib.lean) + [`RuelleZetaSymbolicDynStandalone.lean`](lean/KoopmanChaosRG/RuelleZetaSymbolicDynStandalone.lean) | 7 Mathlib4 / 12 Standalone | Ruelle dynamical zeta function on Golden-Mean SFT (`0` orbit mismatches vs Lucas $L_n$ for $n=1..12$; Euler product $= (1-z-z^2)^{-1}$ err `<= 4.44e-16`; $h_{\mathrm{top}} = \ln\varphi$ err `0.000e0`), super-pole wall ($z=0.65 > 1/\varphi$: meromorphic `-13.79` vs divergent series `4.02e5`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`AnosovCatMapMixingMathlib.lean`](lean/KoopmanChaosRG/AnosovCatMapMixingMathlib.lean) + [`AnosovCatMapMixingStandalone.lean`](lean/KoopmanChaosRG/AnosovCatMapMixingStandalone.lean) | 11 Mathlib4 / 14 Standalone | Arnold hyperbolic Anosov cat map ($\det=1, \operatorname{tr}=3$, exact Lyapunov $\lambda_+ = 2\ln\varphi$, super-exponential Fourier correlation decay), non-hyperbolic parabolic shear wall ($\operatorname{tr}=2$: zero Lyapunov exponent & persistent non-mixing horizontal modes), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PesinEntropyLyapunovSrbMathlib.lean`](lean/KoopmanChaosRG/PesinEntropyLyapunovSrbMathlib.lean) + [`PesinEntropyLyapunovSrbStandalone.lean`](lean/KoopmanChaosRG/PesinEntropyLyapunovSrbStandalone.lean) | 13 Mathlib4 / 13 Standalone | Pesin entropy formula & SRB measures ($SL(2,\mathbb{Z})$ toral $\lambda_+ = \ln(2+\sqrt{3})$ periodic growth err `0.000e0`, skew Bernoulli $h_{\mathrm{KS}}$ err `0.000e0`, variational gap `0.0566`), singular saddle Dirac measure wall ($h_{\mathrm{KS}} = 0 < \lambda_+ = 1.3170$, `100%` deficit), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BetheAnsatzXxzSpinMathlib.lean`](lean/KoopmanChaosRG/BetheAnsatzXxzSpinMathlib.lean) + [`BetheAnsatzXxzSpinStandalone.lean`](lean/KoopmanChaosRG/BetheAnsatzXxzSpinStandalone.lean) | 11 Mathlib4 / 11 Standalone | Coordinate Bethe Ansatz on periodic $L=6$ Heisenberg XXX chain ($2$-magnon singlet $E_0 = -(5+\sqrt{5})/2$ err `0.000e0`, excited `1.11e-15`, $P=\pi$ bound state `4.44e-16`), frustrated Majumdar–Ghosh $J_2 = 1/2$ wall ($wall_shift = (3-\sqrt{5})/2 = 0.3820$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`TodaLatticeIntegrableMathlib.lean`](lean/KoopmanChaosRG/TodaLatticeIntegrableMathlib.lean) + [`TodaLatticeIntegrableStandalone.lean`](lean/KoopmanChaosRG/TodaLatticeIntegrableStandalone.lean) | 9 Mathlib4 / 9 Standalone | Toda exponential lattice Flaschka Lax pair isospectrality (`eig_drift = 1.60e-13`, $\operatorname{Tr}(L^3)$ `1.27e-13`, `h_drift = 3.65e-13`), quartic anharmonic wall ($\varepsilon=0.5$: energy `6.22e-12` while Lax spectrum drifts `0.3568`, `2.29e12x` break), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SharkovskiiPeriod3ChaosMathlib.lean`](lean/KoopmanChaosRG/SharkovskiiPeriod3ChaosMathlib.lean) + [`SharkovskiiPeriod3ChaosStandalone.lean`](lean/KoopmanChaosRG/SharkovskiiPeriod3ChaosStandalone.lean) | 9 Mathlib4 / 8 Standalone | Sharkovskii ordering & Li–Yorke Period-3 chaos on logistic map ($r = 3.835$: all `5/5` prime periods $\lbrace 1,2,3,4,5\rbrace$ locked to `max_res = 1.17e-15`), sub-critical $r = 3.2$ wall (periods `1` & `2` exist, zero period-3 roots with `wall_p3_gap = 0.1191`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`ErgodicBirkhoffRotMathlib.lean`](lean/KoopmanChaosRG/ErgodicBirkhoffRotMathlib.lean) + [`ErgodicBirkhoffRotStandalone.lean`](lean/KoopmanChaosRG/ErgodicBirkhoffRotStandalone.lean) | 8 Mathlib4 / 7 Standalone | Birkhoff Ergodic Theorem on irrational golden-ratio circle rotation (`time_avg = 0.833355` vs `space_avg = 5/6`, `erg_err = 2.15e-5`, smooth `9.36e-5`), rational $\alpha = 1/3$ non-ergodic invariant-orbit wall (`wall_rat_avg = 0.5878` locked to 3-cycle, `wall_err = 7.75e-13`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KacRecurrenceReturnMathlib.lean`](lean/KoopmanChaosRG/KacRecurrenceReturnMathlib.lean) + [`KacRecurrenceReturnStandalone.lean`](lean/KoopmanChaosRG/KacRecurrenceReturnStandalone.lean) | 12 Mathlib4 / 12 Standalone | Kac's Recurrence Lemma $\mathbb{E}_A[\tau_A] = 1/\mu(A)$ (irreducible 4-state Markov chain `max_kac_err = 1.78e-15`, `int_err = 0.000e0`; irrational rotation `rot_mean = 9.999960`), reducible two-component non-ergodic counterexample (`actual = 2.00` vs $1/\mu(A) = 6.6667$, `3.3333x` ratio), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KingmanSubadditiveMathlib.lean`](lean/KoopmanChaosRG/KingmanSubadditiveMathlib.lean) + [`KingmanSubadditiveStandalone.lean`](lean/KoopmanChaosRG/KingmanSubadditiveStandalone.lean) | 10 Mathlib4 / 10 Standalone | Kingman subadditive ergodic theorem and Fekete's lemma (non-normal $2\times 2$ matrix subadditivity `0` viols, $a_n/n \downarrow \ln 2$; Sturmian cocycle top Lyapunov `0.320652`), super-additive $b_n = n\ln n$ divergence boundary (`excess = 13.8629`, `4.00x` growth), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BirkhoffSmaleHorseshoeMathlib.lean`](lean/KoopmanChaosRG/BirkhoffSmaleHorseshoeMathlib.lean) + [`BirkhoffSmaleHorseshoeStandalone.lean`](lean/KoopmanChaosRG/BirkhoffSmaleHorseshoeStandalone.lean) | 10 Mathlib4 / 9 Standalone | Smale horseshoe symbolic dynamics and uniform hyperbolicity (`126/126` periodic orbits for $p=1\dots 6$, `max_orbit_err = 1.13e-13`, `det_err = 0.000e0`, $\dim_H = 1.261860$), sub-critical vertical stretch $\mu = 3/2 < 2$ boundary (`sub_branches = 1`, `sub_htop = 0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KrylovBogoliubovMeasureMathlib.lean`](lean/KoopmanChaosRG/KrylovBogoliubovMeasureMathlib.lean) + [`KrylovBogoliubovMeasureStandalone.lean`](lean/KoopmanChaosRG/KrylovBogoliubovMeasureStandalone.lean) | 10 Mathlib4 / 10 Standalone | Krylov–Bogoliubov invariant measure theorem on compact $S^1$ (golden rotation Cesàro telescoping `tele_err = 3.25e-19`, `inv_defect = 2.41e-4`; period-7 rational rotation `rat_err = 1.59e-17`), non-compact $\mathbb{R}$ translation escape boundary (`esc_mass = 0.001100`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LiouvilleHamiltonianFlowMathlib.lean`](lean/KoopmanChaosRG/LiouvilleHamiltonianFlowMathlib.lean) + [`LiouvilleHamiltonianFlowStandalone.lean`](lean/KoopmanChaosRG/LiouvilleHamiltonianFlowStandalone.lean) | 10 Mathlib4 / 9 Standalone | Liouville phase-space volume preservation for symplectic Störmer–Verlet pendulum flow (`det_err = 2.22e-16`, `symp_area_rel = 1.12e-6`), dissipative damped contraction boundary (`damp_ratio = 0.135335 = e^{-2}`, `damp_err = 9.39e-10`), `10x10` + `8x8` + `6x6` SOS certs. |

---

## Reproducing All Checks

```bash
cd koopman-chaos-and-renormalization-physics
./verify.sh
```

Or individually:
- **Standalone Zero-Mathlib Lean 4 modules (Lean 4.36+):**
```bash
lean lean/KoopmanChaosRG/KoopmanChaosStandalone.lean
lean lean/KoopmanChaosRG/RgCriticalMultigridStandalone.lean
lean lean/KoopmanChaosRG/SpinGlassTapOnsagerStandalone.lean
lean lean/KoopmanChaosRG/Euler2DArakawaCascadeStandalone.lean
lean lean/KoopmanChaosRG/BoseEinsteinCondensateStandalone.lean
lean lean/KoopmanChaosRG/WeylErgodicQmcStandalone.lean
lean lean/KoopmanChaosRG/LorenzLyapunovKaplanStandalone.lean
lean lean/KoopmanChaosRG/IsingOnsagerTransferStandalone.lean
lean lean/KoopmanChaosRG/LaplaceResonanceDampingStandalone.lean
lean lean/KoopmanChaosRG/BirkhoffErgodicMixingStandalone.lean
lean lean/KoopmanChaosRG/FrobeniusPerronTransferStandalone.lean
lean lean/KoopmanChaosRG/KdvSolitonInverseScatteringStandalone.lean
lean lean/KoopmanChaosRG/LyapunovOseledetsBenettinStandalone.lean
lean lean/KoopmanChaosRG/FeigenbaumPeriodDoublingStandalone.lean
lean lean/KoopmanChaosRG/KamTwistIrrationalToriStandalone.lean
lean lean/KoopmanChaosRG/PerronFrobeniusPrimitiveMixingStandalone.lean
lean lean/KoopmanChaosRG/NavierStokesEnstrophyCascadeStandalone.lean
lean lean/KoopmanChaosRG/PoincareBendixsonLimitCycleStandalone.lean
lean lean/KoopmanChaosRG/ArnoldCatErgodicMixingStandalone.lean
lean lean/KoopmanChaosRG/VanDerPolRelaxationOscillatorStandalone.lean
lean lean/KoopmanChaosRG/FloquetMathieuParametricResStandalone.lean
lean lean/KoopmanChaosRG/LogisticBifurcationSharkovskyStandalone.lean
lean lean/KoopmanChaosRG/DuffingHomoclinicMelnikovStandalone.lean
lean lean/KoopmanChaosRG/HenonMapStrangeAttractorStandalone.lean
lean lean/KoopmanChaosRG/LaplaceBeltramiHeatKernelStandalone.lean
lean lean/KoopmanChaosRG/BirkhoffPoincareRecurrenceShiftStandalone.lean
lean lean/KoopmanChaosRG/KuramotoPhaseSyncOrderStandalone.lean
lean lean/KoopmanChaosRG/KuboGreenLinearResponseStandalone.lean
lean lean/KoopmanChaosRG/RosslerSpiralChaosStandalone.lean
lean lean/KoopmanChaosRG/TakensDelayEmbeddingStandalone.lean
lean lean/KoopmanChaosRG/HofstadterButterflyHarperStandalone.lean
lean lean/KoopmanChaosRG/NekhoroshevExponentialStabStandalone.lean
lean lean/KoopmanChaosRG/RuelleZetaSymbolicDynStandalone.lean
lean lean/KoopmanChaosRG/AnosovCatMapMixingStandalone.lean
lean lean/KoopmanChaosRG/PesinEntropyLyapunovSrbStandalone.lean
lean lean/KoopmanChaosRG/BetheAnsatzXxzSpinStandalone.lean
lean lean/KoopmanChaosRG/TodaLatticeIntegrableStandalone.lean
lean lean/KoopmanChaosRG/SharkovskiiPeriod3ChaosStandalone.lean
lean lean/KoopmanChaosRG/ErgodicBirkhoffRotStandalone.lean
lean lean/KoopmanChaosRG/KacRecurrenceReturnStandalone.lean
lean lean/KoopmanChaosRG/KingmanSubadditiveStandalone.lean
lean lean/KoopmanChaosRG/BirkhoffSmaleHorseshoeStandalone.lean
lean lean/KoopmanChaosRG/KrylovBogoliubovMeasureStandalone.lean
lean lean/KoopmanChaosRG/LiouvilleHamiltonianFlowStandalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Detailed Specifications

Full derivations, boundary analyses, and numerical verification tables are documented in [`docs/`](docs/).
