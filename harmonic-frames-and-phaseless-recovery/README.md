# Harmonic Tight Frames, Phaseless Recovery & Lorentzian Sparsification — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization, standalone zero-Mathlib Lean 4 suites, and **Pure-Rust (`-O`, zero external crates)** numerical verifiers spanning zero-mul symplectic-bent Walsh–Hadamard real ETFs & Paley/Heisenberg frames, Grassmannian subspace fusion frames & $p=6$ Sidelnikov Orthoplex trap escape, zero-SDP algebraic polarization phase retrieval, Nyquist-locked cyclic/dihedral bispectrum MRA, and real-stable/Lorentzian deterministic BSS Ramanujan spectral sparsification.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 98 Lean 4 modules.
- **Clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice]`, or constructive).
- **Zero external Rust crates** in all 49 numerical verifiers.

---

## Directory Structure

```text
harmonic-frames-and-phaseless-recovery/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated kernel, axiom, hygiene & Rust verifier
├── lean/
│   ├── HarmonicFramesPhaseless.lean
│   └── HarmonicFramesPhaseless/
│   │   ├── HarmonicETFMathlib.lean
│   │   ├── HarmonicETFStandalone.lean
│   │   ├── FusionSubspaceFrameMathlib.lean
│   │   ├── FusionSubspaceFrameStandalone.lean
│   │   ├── PhaseRetrievalMathlib.lean
│   │   ├── PhaseRetrievalStandalone.lean
│   │   ├── BispectrumMraMathlib.lean
│   │   ├── BispectrumMraStandalone.lean
│   │   ├── LorentzianSparsifierMathlib.lean
│   │   ├── LorentzianSparsifierStandalone.lean
│   │   ├── DppSubmodularMathlib.lean
│   │   ├── DppSubmodularStandalone.lean
│   │   ├── LatticeVoronoiCvpMathlib.lean
│   │   ├── LatticeVoronoiCvpStandalone.lean
│   │   ├── OctonionMoufangMathlib.lean
│   │   ├── OctonionMoufangStandalone.lean
│   │   ├── CyclotomicNttLweMathlib.lean
│   │   ├── CyclotomicNttLweStandalone.lean
│   │   ├── GroupTestingRipMathlib.lean
│   │   ├── GroupTestingRipStandalone.lean
│   │   ├── GaloisLfsrFrobeniusMathlib.lean
│   │   ├── GaloisLfsrFrobeniusStandalone.lean
│   │   ├── ChebyshevSpectralRungeMathlib.lean
│   │   ├── ChebyshevSpectralRungeStandalone.lean
│   │   ├── LevinsonToeplitzSzegoMathlib.lean
│   │   ├── LevinsonToeplitzSzegoStandalone.lean
│   │   ├── MinkowskiLatticePackingMathlib.lean
│   │   ├── MinkowskiLatticePackingStandalone.lean
│   │   ├── GaussLegendreQuadratureMathlib.lean
│   │   ├── GaussLegendreQuadratureStandalone.lean
│   │   ├── GershgorinBrauerOvalsMathlib.lean
│   │   ├── GershgorinBrauerOvalsStandalone.lean
│   │   ├── NyquistParsevalAliasingMathlib.lean
│   │   ├── NyquistParsevalAliasingStandalone.lean
│   │   ├── HouseholderQrLauchliMathlib.lean
│   │   ├── HouseholderQrLauchliStandalone.lean
│   │   ├── HeisenbergGaborUncertaintyMathlib.lean
│   │   ├── HeisenbergGaborUncertaintyStandalone.lean
│   │   ├── HilbertLegendreOrthogMathlib.lean
│   │   ├── HilbertLegendreOrthogStandalone.lean
│   │   ├── WeylPerturbationPseudospectrumMathlib.lean
│   │   ├── WeylPerturbationPseudospectrumStandalone.lean
│   │   ├── GibbsFejerFourierMathlib.lean
│   │   ├── GibbsFejerFourierStandalone.lean
│   │   ├── LegendreGaussLobattoCollocationMathlib.lean
│   │   ├── LegendreGaussLobattoCollocationStandalone.lean
│   │   ├── GramSchmidtCgsMgsMathlib.lean
│   │   ├── GramSchmidtCgsMgsStandalone.lean
│   │   ├── KramersKronigHilbertMathlib.lean
│   │   ├── KramersKronigHilbertStandalone.lean
│   │   ├── GaussLucasMardenZerosMathlib.lean
│   │   ├── GaussLucasMardenZerosStandalone.lean
│   │   ├── PaleyWienerSincSamplingMathlib.lean
│   │   ├── PaleyWienerSincSamplingStandalone.lean
│   │   ├── StationaryPhaseOscillatoryMathlib.lean
│   │   ├── StationaryPhaseOscillatoryStandalone.lean
│   │   ├── GaborFrameBalianLowObstructionMathlib.lean
│   │   ├── GaborFrameBalianLowObstructionStandalone.lean
│   │   ├── HaarMultiresolutionWaveletMathlib.lean
│   │   ├── HaarMultiresolutionWaveletStandalone.lean
│   │   ├── JohnsonLindenstraussEmbedMathlib.lean
│   │   ├── JohnsonLindenstraussEmbedStandalone.lean
│   │   ├── BonamiBecknerHypercontractMathlib.lean
│   │   ├── BonamiBecknerHypercontractStandalone.lean
│   │   ├── PronyExponentialSpectralMathlib.lean
│   │   ├── PronyExponentialSpectralStandalone.lean
│   │   ├── KhintchineRademacherMomentMathlib.lean
│   │   ├── KhintchineRademacherMomentStandalone.lean
│   │   ├── RemezEquioscillationChebyshevMathlib.lean
│   │   ├── RemezEquioscillationChebyshevStandalone.lean
│   │   ├── HardyLittlewoodMaximalMathlib.lean
│   │   ├── HardyLittlewoodMaximalStandalone.lean
│   │   ├── SlepianProlateWavefunctionMathlib.lean
│   │   ├── SlepianProlateWavefunctionStandalone.lean
│   │   ├── EspritSubspaceFrequencyMathlib.lean
│   │   ├── EspritSubspaceFrequencyStandalone.lean
│   │   ├── CesaroFejerSummabilityMathlib.lean
│   │   ├── CesaroFejerSummabilityStandalone.lean
│   │   ├── HilbertTransformKramersMathlib.lean
│   │   ├── HilbertTransformKramersStandalone.lean
│   │   ├── BanachSteinhausUniformMathlib.lean
│   │   ├── BanachSteinhausUniformStandalone.lean
│   │   ├── BernsteinMarkovPolyIneqMathlib.lean
│   │   ├── BernsteinMarkovPolyIneqStandalone.lean
│   │   ├── RiemannLebesgueOscillatoryMathlib.lean
│   │   ├── RiemannLebesgueOscillatoryStandalone.lean
│   │   ├── HausdorffYoungFourierMathlib.lean
│   │   ├── HausdorffYoungFourierStandalone.lean
│   │   ├── YoungConvInequalityMathlib.lean
│   │   ├── YoungConvInequalityStandalone.lean
│   │   ├── WienerTauberianConvMathlib.lean
│   │   ├── WienerTauberianConvStandalone.lean
│   │   ├── HardyTauberianAbelMathlib.lean
│   │   ├── HardyTauberianAbelStandalone.lean
│   │   ├── PeterWeylCompactGroupMathlib.lean
│   │   ├── PeterWeylCompactGroupStandalone.lean
│   │   ├── LittlewoodPaleyDyadicMathlib.lean
│   │   ├── LittlewoodPaleyDyadicStandalone.lean
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`harmonic_frames_phaseless_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/
│   │       ├── harmonic_etf_verifier.rs
│   │       ├── fusion_subspace_verifier.rs
│   │       ├── phase_retrieval_verifier.rs
│   │       ├── bispectrum_mra_verifier.rs
│   │       ├── lorentzian_sparsifier_verifier.rs
│   │       ├── dpp_submodular_verifier.rs
│   │       ├── lattice_voronoi_cvp_verifier.rs
│   │       ├── octonion_moufang_verifier.rs
│   │       ├── cyclotomic_ntt_lwe_verifier.rs
│   │       ├── group_testing_rip_verifier.rs
│   │       ├── galois_lfsr_frobenius_verifier.rs
│   │       ├── chebyshev_spectral_runge_verifier.rs
│   │       ├── levinson_toeplitz_szego_verifier.rs
│   │       ├── minkowski_lattice_packing_verifier.rs
│   │       ├── gauss_legendre_quadrature_verifier.rs
│   │       ├── gershgorin_brauer_ovals_verifier.rs
│   │       ├── nyquist_parseval_aliasing_verifier.rs
│   │       ├── householder_qr_lauchli_verifier.rs
│   │       ├── heisenberg_gabor_uncertainty_verifier.rs
│   │       ├── hilbert_legendre_orthog_verifier.rs
│   │       ├── weyl_perturbation_pseudospectrum_verifier.rs
│   │       ├── gibbs_fejer_fourier_verifier.rs
│   │       ├── legendre_gauss_lobatto_verifier.rs
│   │       ├── gram_schmidt_cgs_mgs_verifier.rs
│   │       ├── kramers_kronig_hilbert_verifier.rs
│   │       ├── gauss_lucas_marden_zeros_verifier.rs
│   │       ├── paley_wiener_sinc_sampling_verifier.rs
│   │       ├── stationary_phase_oscillatory_verifier.rs
│   │       ├── gabor_balian_low_verifier.rs
│   │       ├── haar_wavelet_mra_verifier.rs
│   │       ├── johnson_lindenstrauss_verifier.rs
│   │       ├── bonami_beckner_hypercontract_verifier.rs
│   │       ├── prony_exponential_spectral_verifier.rs
│   │       ├── khintchine_rademacher_verifier.rs
│   │       ├── remez_equioscillation_verifier.rs
│   │       ├── hardy_littlewood_maximal_verifier.rs
│   │       ├── slepian_prolate_wavefunction_verifier.rs
│   │       ├── esprit_subspace_frequency_verifier.rs
│   │       ├── cesaro_fejer_summability_verifier.rs
│   │       ├── hilbert_transform_kramers_verifier.rs
│   │       ├── banach_steinhaus_uniform_verifier.rs
│   │       ├── bernstein_markov_poly_ineq_verifier.rs
│   │       ├── riemann_lebesgue_oscillatory_verifier.rs
│   │       ├── hausdorff_young_fourier_verifier.rs
│   │       ├── young_conv_inequality_verifier.rs
│   │       ├── wiener_tauberian_conv_verifier.rs
│   │       ├── hardy_tauberian_abel_verifier.rs
│   │       ├── peter_weyl_compact_group_verifier.rs
│   │       ├── littlewood_paley_dyadic_verifier.rs
│   └── results/
│   │       ├── harmonic_etf_audit.json
│   │       ├── fusion_subspace_audit.json
│   │       ├── phase_retrieval_audit.json
│   │       ├── bispectrum_mra_audit.json
│   │       ├── lorentzian_sparsifier_audit.json
│   │       ├── dpp_submodular_audit.json
│   │       ├── lattice_voronoi_cvp_audit.json
│   │       ├── octonion_moufang_audit.json
│   │       ├── cyclotomic_ntt_lwe_audit.json
│   │       ├── group_testing_rip_audit.json
│   │       ├── galois_lfsr_frobenius_audit.json
│   │       ├── chebyshev_spectral_runge_audit.json
│   │       ├── levinson_toeplitz_szego_audit.json
│   │       ├── minkowski_lattice_packing_audit.json
│   │       ├── gauss_legendre_quadrature_audit.json
│   │       ├── gershgorin_brauer_ovals_audit.json
│   │       ├── nyquist_parseval_aliasing_audit.json
│   │       ├── householder_qr_lauchli_audit.json
│   │       ├── heisenberg_gabor_uncertainty_audit.json
│   │       ├── hilbert_legendre_orthog_audit.json
│   │       ├── weyl_perturbation_pseudospectrum_audit.json
│   │       ├── gibbs_fejer_fourier_audit.json
│   │       ├── legendre_gauss_lobatto_audit.json
│   │       ├── gram_schmidt_cgs_mgs_audit.json
│   │       ├── kramers_kronig_hilbert_audit.json
│   │       ├── gauss_lucas_marden_zeros_audit.json
│   │       ├── paley_wiener_sinc_sampling_audit.json
│   │       ├── stationary_phase_oscillatory_audit.json
│   │       ├── gabor_balian_low_audit.json
│   │       ├── haar_wavelet_mra_audit.json
│   │       ├── johnson_lindenstrauss_audit.json
│   │       ├── bonami_beckner_hypercontract_audit.json
│   │       ├── prony_exponential_spectral_audit.json
│   │       ├── khintchine_rademacher_audit.json
│   │       ├── remez_equioscillation_audit.json
│   │       ├── hardy_littlewood_maximal_audit.json
│   │       ├── slepian_prolate_wavefunction_audit.json
│   │       ├── esprit_subspace_frequency_audit.json
│   │       ├── cesaro_fejer_summability_audit.json
│   │       ├── hilbert_transform_kramers_audit.json
│   │       ├── banach_steinhaus_uniform_audit.json
│   │       ├── bernstein_markov_poly_ineq_audit.json
│   │       ├── riemann_lebesgue_oscillatory_audit.json
│   │       ├── hausdorff_young_fourier_audit.json
│   │       ├── young_conv_inequality_audit.json
│   │       ├── wiener_tauberian_conv_audit.json
│   │       ├── hardy_tauberian_abel_audit.json
│   │       ├── peter_weyl_compact_group_audit.json
│   │       ├── littlewood_paley_dyadic_audit.json
└── docs/
│   ├── HARMONIC_ETF_RADON_FRAME_SPEC.md
│   ├── FUSION_SUBSPACE_FRAME_SPEC.md
│   ├── PHASELESS_POLARIZATION_RADON_SPEC.md
│   ├── BISPECTRUM_ORBIT_MRA_SPEC.md
│   ├── LORENTZIAN_RAMANUJAN_SPARSIFIER_SPEC.md
│   ├── DPP_SUBMODULAR_DIVERSITY_SPEC.md
│   ├── LATTICE_VORONOI_CVP_SPEC.md
│   ├── OCTONION_MOUFANG_G2_SPEC.md
│   ├── CYCLOTOMIC_NTT_LWE_SPEC.md
│   ├── GROUP_TESTING_RIP_SPEC.md
│   ├── GALOIS_LFSR_FROBENIUS_SPEC.md
│   ├── CHEBYSHEV_SPECTRAL_RUNGE_SPEC.md
│   ├── LEVINSON_TOEPLITZ_SZEGO_SPEC.md
│   ├── MINKOWSKI_LATTICE_PACKING_SPEC.md
│   ├── GAUSS_LEGENDRE_QUADRATURE_SPEC.md
│   ├── GERSHGORIN_BRAUER_OVALS_SPEC.md
│   ├── NYQUIST_PARSEVAL_ALIASING_SPEC.md
│   ├── HOUSEHOLDER_QR_LAUCHLI_SPEC.md
│   ├── HEISENBERG_GABOR_UNCERTAINTY_SPEC.md
│   ├── HILBERT_LEGENDRE_ORTHOG_SPEC.md
│   ├── WEYL_PERTURBATION_PSEUDOSPECTRUM_SPEC.md
│   ├── GIBBS_FEJER_FOURIER_SPEC.md
│   ├── LEGENDRE_GAUSS_LOBATTO_SPEC.md
│   ├── GRAM_SCHMIDT_CGS_MGS_SPEC.md
│   ├── KRAMERS_KRONIG_HILBERT_SPEC.md
│   ├── GAUSS_LUCAS_MARDEN_ZEROS_SPEC.md
│   ├── PALEY_WIENER_SINC_SAMPLING_SPEC.md
│   ├── STATIONARY_PHASE_OSCILLATORY_SPEC.md
│   ├── GABOR_FRAME_BALIAN_LOW_OBSTRUCTION_SPEC.md
│   ├── HAAR_MULTIRESOLUTION_WAVELET_SPEC.md
│   ├── JOHNSON_LINDENSTRAUSS_EMBED_SPEC.md
│   ├── BONAMI_BECKNER_HYPERCONTRACT_SPEC.md
│   ├── PRONY_EXPONENTIAL_SPECTRAL_SPEC.md
│   ├── KHINTCHINE_RADEMACHER_MOMENT_SPEC.md
│   ├── REMEZ_EQUIOSCILLATION_CHEBYSHEV_SPEC.md
│   ├── HARDY_LITTLEWOOD_MAXIMAL_SPEC.md
│   ├── SLEPIAN_PROLATE_WAVEFUNCTION_SPEC.md
│   ├── ESPRIT_SUBSPACE_FREQUENCY_SPEC.md
│   ├── CESARO_FEJER_SUMMABILITY_SPEC.md
│   ├── HILBERT_TRANSFORM_KRAMERS_SPEC.md
│   ├── BANACH_STEINHAUS_UNIFORM_SPEC.md
│   ├── BERNSTEIN_MARKOV_POLY_INEQ_SPEC.md
│   ├── RIEMANN_LEBESGUE_OSCILLATORY_SPEC.md
│   ├── HAUSDORFF_YOUNG_FOURIER_SPEC.md
│   ├── YOUNG_CONV_INEQUALITY_SPEC.md
│   ├── WIENER_TAUBERIAN_CONV_SPEC.md
│   ├── HARDY_TAUBERIAN_ABEL_SPEC.md
│   ├── PETER_WEYL_COMPACT_GROUP_SPEC.md
│   ├── LITTLEWOOD_PALEY_DYADIC_SPEC.md
```

---

## Formal Lean 4 Modules (539 Mathlib4 + 651 Standalone Theorems, `0 sorry`)

| Modules | Verified Theorems | Scope & Numerical Verification |
| :--- | :--- | :--- |
| [`HarmonicETFMathlib.lean`](lean/HarmonicFramesPhaseless/HarmonicETFMathlib.lean) + [`HarmonicETFStandalone.lean`](lean/HarmonicFramesPhaseless/HarmonicETFStandalone.lean) | 22 Mathlib4 / 22 Standalone | Zero-mul symplectic-bent WH real ETFs (`1.0000x` Welch saturation, `64.25x` faster than Gaussian JL, `86.0%` vs `52.5%` OMP at `k=6`), Paley & Heisenberg-Weyl Alltop frames, two `8x8` + two `6x6` SOS certs. |
| [`FusionSubspaceFrameMathlib.lean`](lean/HarmonicFramesPhaseless/FusionSubspaceFrameMathlib.lean) + [`FusionSubspaceFrameStandalone.lean`](lean/HarmonicFramesPhaseless/FusionSubspaceFrameStandalone.lean) | 21 Mathlib4 / 21 Standalone | Kronecker-lifted Bent fusion frames (`1.0000x` CHS chordal simplex, `64.17%` vs `0.00%` scalar OMP, `23.62x` faster), Gerzon-breaking MUB Orthoplex 2-design & $p=6$ Sidelnikov trap escape (`0.912 -> 0.500`), two `10x10` + `8x8` SOS certs. |
| [`PhaseRetrievalMathlib.lean`](lean/HarmonicFramesPhaseless/PhaseRetrievalMathlib.lean) + [`PhaseRetrievalStandalone.lean`](lean/HarmonicFramesPhaseless/PhaseRetrievalStandalone.lean) | 20 Mathlib4 / 21 Standalone | Zero-SDP algebraic polarization + Cayley expander sign sync (`100.0%` exact phaseless recovery at `N=3d`, `+28.1 dB` vs Rand-WF, `66.75x` faster than TruncSpec-WF), `> 50 dB` sign-free 12-bit spectral codec, two `10x10` + `8x8` SOS certs. |
| [`BispectrumMraMathlib.lean`](lean/HarmonicFramesPhaseless/BispectrumMraMathlib.lean) + [`BispectrumMraStandalone.lean`](lean/HarmonicFramesPhaseless/BispectrumMraStandalone.lean) | 20 Mathlib4 / 21 Standalone | Nyquist integer-shift gauge-locked cyclic/dihedral bispectrum MRA (`+18.1 dB` at `36x` noise `SNR = 0.028`, `5.58x` Einstein-from-noise suppression, motion-vector-free 2D tile fusion), two `10x10` + `8x8` SOS certs. |
| [`LorentzianSparsifierMathlib.lean`](lean/HarmonicFramesPhaseless/LorentzianSparsifierMathlib.lean) + [`LorentzianSparsifierStandalone.lean`](lean/HarmonicFramesPhaseless/LorentzianSparsifierStandalone.lean) | 20 Mathlib4 / 20 Standalone | Deterministic BSS dual-barrier `O(N)` sparsifier (`kappa = 3.87` vs `97.0` Leverage / `259.6` Uniform), `100%` deterministic MSS 2-lift Ramanujan expanders..12` polynomials, `10x10` + `8x8` SOS certs. |
| [`DppSubmodularMathlib.lean`](lean/HarmonicFramesPhaseless/DppSubmodularMathlib.lean) + [`DppSubmodularStandalone.lean`](lean/HarmonicFramesPhaseless/DppSubmodularStandalone.lean) | 20 Mathlib4 / 20 Standalone | Fast `O(k^2 N)` Cholesky-DPP (`1.78e-15` log-det err) & exact Koteljanskii 3x3 submodular identity (`100%` orthogonal needle recall vs `0%` Top-k, `17.0x` larger volume, `0` negative-association violations across `4,560` pairs), periodic `T^2` blue-noise rays (`4.32x` lower quadrature error), `10x10` + `8x8` SOS certs. |
| [`LatticeVoronoiCvpMathlib.lean`](lean/HarmonicFramesPhaseless/LatticeVoronoiCvpMathlib.lean) + [`LatticeVoronoiCvpStandalone.lean`](lean/HarmonicFramesPhaseless/LatticeVoronoiCvpStandalone.lean) | 21 Mathlib4 / 21 Standalone | LLL + exact Schnorr–Euchner Voronoi-cell CVP collapsing orthogonality defect `2.68e9x` (`216.4x` lower MSE vs unreduced Babai / `334.8x` vs naive at `d=8`), Conway–Sloane algebraic $E_8$ quantizer (`64.3 ns/vec`, `+0.655 dB` / `1.1627x` lower MSE at unit covolume), `10x10` + exact `8x8` $E_8$ Cartan + exact `6x6` $E_6$ SOS certs. |
| [`OctonionMoufangMathlib.lean`](lean/HarmonicFramesPhaseless/OctonionMoufangMathlib.lean) + [`OctonionMoufangStandalone.lean`](lean/HarmonicFramesPhaseless/OctonionMoufangStandalone.lean) | 15 Mathlib4 / 16 Standalone | 8D Octonion ($\mathbb{O}$) Degen–Graves composition (`0.00e0` err), Moufang alternativity (`1.12e-15`), 7D $G_2$ cross product (`2.78e-16`), 1,000-layer deep 8D unit-octonion mixing (`8x` fewer params, `9.99e-16` drift vs dense `1.79e-21` collapse), 16D Sedenion Hurwitz zero-divisor wall, `10x10` + `8x8` SOS certs. |
| [`CyclotomicNttLweMathlib.lean`](lean/HarmonicFramesPhaseless/CyclotomicNttLweMathlib.lean) + [`CyclotomicNttLweStandalone.lean`](lean/HarmonicFramesPhaseless/CyclotomicNttLweStandalone.lean) | 19 Mathlib4 / 16 Standalone | Negacyclic Cooley–Tukey / Gentleman–Sande NTT in $\mathbb{Z}_{12289}[x]/(x^N+1)$ (`18.8x` speedup at `N=1024`, `0` bit errors), Micciancio–Peikert base-4 gadget decomposition (`27.2x` homomorphic noise collapse, `40/40` vs `0/40` decryption), Kyber/Dilithium `ZMod` roots, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GroupTestingRipMathlib.lean`](lean/HarmonicFramesPhaseless/GroupTestingRipMathlib.lean) + [`GroupTestingRipStandalone.lean`](lean/HarmonicFramesPhaseless/GroupTestingRipStandalone.lean) | 17 Mathlib4 / 19 Standalone | Explicit Kautz–Singleton $d$-disjunct Reed–Solomon group testing & Gershgorin coherence RIP (`200/200` exact with `0` FP on $\mathbb{F}_7$ vs random `174/200` / `30` FP; `200/200 = 100%` at `11.0x` compression on $\mathbb{F}_{11}$; `d=7 > 3` wall `0/50`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaloisLfsrFrobeniusMathlib.lean`](lean/HarmonicFramesPhaseless/GaloisLfsrFrobeniusMathlib.lean) + [`GaloisLfsrFrobeniusStandalone.lean`](lean/HarmonicFramesPhaseless/GaloisLfsrFrobeniusStandalone.lean) | 15 Mathlib4 / 20 Standalone | Galois finite fields $\mathbb{F}_{2^m}$, primitive LFSR maximal $2^m-1$ periods (`31, 127, 1023, 4095`), ideal Golomb two-level autocorrelation (`R(0)=+127, R(tau)=-1` across all 126 shifts, `0` dev), AES $\mathbb{F}_{256}$ Frobenius (`0/65,536` violations), reducible `15.9x` collapse wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`ChebyshevSpectralRungeMathlib.lean`](lean/HarmonicFramesPhaseless/ChebyshevSpectralRungeMathlib.lean) + [`ChebyshevSpectralRungeStandalone.lean`](lean/HarmonicFramesPhaseless/ChebyshevSpectralRungeStandalone.lean) | 12 Mathlib4 / 16 Standalone | Chebyshev–Lobatto spectral interpolation beating equispaced Runge explosion by `392.1x` at `N=16` and `31,499.0x` at `N=24` (`Leb = 2.98` vs `1.38e5`), exact minimax monic degree-8 equioscillation (`1/128`, `0.00e0` err, `128x` tighter than $x^8$), $\lvert x\rvert$ algebraic $O(1/N)$ wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`LevinsonToeplitzSzegoMathlib.lean`](lean/HarmonicFramesPhaseless/LevinsonToeplitzSzegoMathlib.lean) + [`LevinsonToeplitzSzegoStandalone.lean`](lean/HarmonicFramesPhaseless/LevinsonToeplitzSzegoStandalone.lean) | 12 Mathlib4 / 14 Standalone | Levinson–Durbin $O(N^2)$ SPD Toeplitz solver (`53.6x` speedup over dense $O(N^3)$ at `N=256`, `max_err = 5.61e-15`, `0` Schur-Cohn violations), exact Kac–Murdock–Szego determinant factorization (`0.262144`, `err = 0.00e0`), indefinite Toeplitz wall ($\lvert k_2\rvert = 6.8947 > 1, e_2 = -8.8421 < 0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`MinkowskiLatticePackingMathlib.lean`](lean/HarmonicFramesPhaseless/MinkowskiLatticePackingMathlib.lean) + [`MinkowskiLatticePackingStandalone.lean`](lean/HarmonicFramesPhaseless/MinkowskiLatticePackingStandalone.lean) | 8 Mathlib4 / 9 Standalone | Minkowski Geometry of Numbers & Hermite sphere packings ($E_8$ `16.0x` denser than $\mathbb{Z}^8$, $D_4$ `2.0x`, $A_2$ `0.9069`), `0/500` Minkowski disk & Hermite $\gamma_2 = 2/\sqrt{3}$ violations under Lagrange–Gauss SVP, open-box $(-1,1)^2$ Vol $= 4 = 2^2\det(\mathbb{Z}^2)$ wall (`0` nonzero lattice points), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaussLegendreQuadratureMathlib.lean`](lean/HarmonicFramesPhaseless/GaussLegendreQuadratureMathlib.lean) + [`GaussLegendreQuadratureStandalone.lean`](lean/HarmonicFramesPhaseless/GaussLegendreQuadratureStandalone.lean) | 14 Mathlib4 / 14 Standalone | Gauss–Legendre $2n - 1$ quadrature (`n = 8`: exact through degree 15 to `5.55e-17`, weight sum `2.0` err `0.00e0`, `0.00e0` error on $e^x$ = `1.60e14x` sharper than 8-point Trapezoid), degree-$2n = 16$ orthogonal-polynomial wall ($P_8(x)^2$: exact `2/17` vs GL `9.47e-32`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GershgorinBrauerOvalsMathlib.lean`](lean/HarmonicFramesPhaseless/GershgorinBrauerOvalsMathlib.lean) + [`GershgorinBrauerOvalsStandalone.lean`](lean/HarmonicFramesPhaseless/GershgorinBrauerOvalsStandalone.lean) | 11 Mathlib4 / 14 Standalone | Gershgorin circles & Brauer Cassini ovals (`0` viol on `6x6` SDD, $\lambda_{\min} = 5.4147 \ge \text{Brauer } 3.9324 > \text{Gershgorin } 3.1000$), Levy–Desplanques nonsingularity (`0/200` viol on random `5x5` SDD), weak-DD $C_4$ graph Laplacian singularity wall ($\lambda_{\min} = 2.22\mathrm{e-}16$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`NyquistParsevalAliasingMathlib.lean`](lean/HarmonicFramesPhaseless/NyquistParsevalAliasingMathlib.lean) + [`NyquistParsevalAliasingStandalone.lean`](lean/HarmonicFramesPhaseless/NyquistParsevalAliasingStandalone.lean) | 9 Mathlib4 / 12 Standalone | Nyquist–Shannon bandlimited reconstruction ($f_{\max}=11, f_s=32 > 22$: `1.47e-14` off-grid err across 500 pts, `7.11e-15` Parseval $E = 52.0$ err), exact $f_s/2$ phase-blind boundary (`1.08e-14`), sub-Nyquist $f_s=16$ aliasing wall (`11 Hz -> 5 Hz`, err `1.1797` = `8.05e13x` worse), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HouseholderQrLauchliMathlib.lean`](lean/HarmonicFramesPhaseless/HouseholderQrLauchliMathlib.lean) + [`HouseholderQrLauchliStandalone.lean`](lean/HarmonicFramesPhaseless/HouseholderQrLauchliStandalone.lean) | 10 Mathlib4 / 12 Standalone | Householder QR unconditional orthogonality vs CGS cancellation on Lauchli matrix ($\varepsilon = 10^{-7}$: `2.22e-16` vs MGS `1.63e-9` vs CGS `0.01328`; $\varepsilon = 10^{-8}$: `2.22e-16` vs CGS `0.5000` = `2.25e15x` tighter), rank-1 $\varepsilon = 0$ wall (`det = 0.00e0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HeisenbergGaborUncertaintyMathlib.lean`](lean/HarmonicFramesPhaseless/HeisenbergGaborUncertaintyMathlib.lean) + [`HeisenbergGaborUncertaintyStandalone.lean`](lean/HarmonicFramesPhaseless/HeisenbergGaborUncertaintyStandalone.lean) | 6 Mathlib4 / 10 Standalone | Heisenberg–Gabor time-frequency uncertainty saturation across 6 Gaussian scales ($\sigma_x \sigma_k = 0.500000000$, err `3.015e-7`) & Hermite–Gauss ladder $n = 0..3$ (`0.5, 1.5, 2.5, 3.5`, err `7.425e-8`), compact boxcar wall (`3.988x` linear $\sigma_k^2$ blowup, $\sigma_x \sigma_k = 4.6115 \gg 0.5$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HilbertLegendreOrthogMathlib.lean`](lean/HarmonicFramesPhaseless/HilbertLegendreOrthogMathlib.lean) + [`HilbertLegendreOrthogStandalone.lean`](lean/HarmonicFramesPhaseless/HilbertLegendreOrthogStandalone.lean) | 12 Mathlib4 / 14 Standalone | Legendre $L^2[-1,1]$ orthogonality (`P_0..P_6`, `28` inner products: max err `2.012e-11`) & Christoffel–Darboux identity (`50` pairs: max err `1.332e-15`), Hilbert monomial Gram matrix $H_8$ ill-conditioning wall ($\kappa_\infty(H_8) = 3.387 \times 10^{10}$ vs $\kappa(\text{Legendre}) = 1.0$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`WeylPerturbationPseudospectrumMathlib.lean`](lean/HarmonicFramesPhaseless/WeylPerturbationPseudospectrumMathlib.lean) + [`WeylPerturbationPseudospectrumStandalone.lean`](lean/HarmonicFramesPhaseless/WeylPerturbationPseudospectrumStandalone.lean) | 8 Mathlib4 / 13 Standalone | Weyl Hermitian eigenvalue perturbation (`0/600` viol on `6x6`, max $\lvert \Delta\lambda \rvert / \lVert E \rVert_2 = 0.979575 \le 1$) & PSD monotonicity (`0/300` viol), non-normal `8x8` Jordan block $J_8 + 10^{-8} e_8 e_1^T$ pseudospectrum wall (`10,000,000x` Weyl violation: $\lvert \Delta\lambda \rvert = 0.1$, res `1.36e-20`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GibbsFejerFourierMathlib.lean`](lean/HarmonicFramesPhaseless/GibbsFejerFourierMathlib.lean) + [`GibbsFejerFourierStandalone.lean`](lean/HarmonicFramesPhaseless/GibbsFejerFourierStandalone.lean) | 5 Mathlib4 / 9 Standalone | Wilbraham–Gibbs persistent Fourier overshoot (`1.178980` = `8.949%` of jump across $N = 50, 200, 1000$, err `8.333e-8`) vs Fejér Cesàro kernel positivity (`0/1,999` viol, max `0.998408 <= 1`), $L^\infty$ vs $L^2$ convergence wall ($\lVert S_{1000} - f \rVert_\infty \ge 0.17898$ while $L^2$ tail $= 1.986\mathrm{e-}4$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LegendreGaussLobattoCollocationMathlib.lean`](lean/HarmonicFramesPhaseless/LegendreGaussLobattoCollocationMathlib.lean) + [`LegendreGaussLobattoCollocationStandalone.lean`](lean/HarmonicFramesPhaseless/LegendreGaussLobattoCollocationStandalone.lean) | 9 Mathlib4 / 9 Standalone | Legendre–Gauss–Lobatto (`LGL`) spectral quadrature (`max_quad_err = 1.665e-16` through degree $2N-1=23$), Summation-by-Parts $W D + D^T W = B$ (`3.331e-16`) & $e^x$ collocation (`8.06e-13`), Runge equispaced explosion wall (`257.21` vs LGL `0.00756` = `34,027x` sharper), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GramSchmidtCgsMgsMathlib.lean`](lean/HarmonicFramesPhaseless/GramSchmidtCgsMgsMathlib.lean) + [`GramSchmidtCgsMgsStandalone.lean`](lean/HarmonicFramesPhaseless/GramSchmidtCgsMgsStandalone.lean) | 4 Mathlib4 / 8 Standalone | Kahan–Parlett reorthogonalized CGS2 vs MGS vs CGS on Hilbert $H_6$ (`5.672e-16` vs MGS `2.724e-10` vs CGS `7.131e-5` = `1.257e11x` sharper; recon `1.02e-16`), Hilbert $H_8$ CGS collapse wall (`1.4376` vs CGS2 `5.998e-16` = `2.40e15x` sharper), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KramersKronigHilbertMathlib.lean`](lean/HarmonicFramesPhaseless/KramersKronigHilbertMathlib.lean) + [`KramersKronigHilbertStandalone.lean`](lean/HarmonicFramesPhaseless/KramersKronigHilbertStandalone.lean) | 10 Mathlib4 / 14 Standalone | Causal Kramers–Kronig Hilbert dispersion relations on Lorentzian/Drude susceptibilities, exact Hilbert transform anti-involution $\mathcal{H}^2 = -I$ & Paley–Wiener causality, acausal Gaussian dispersion violation wall, `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaussLucasMardenZerosMathlib.lean`](lean/HarmonicFramesPhaseless/GaussLucasMardenZerosMathlib.lean) + [`GaussLucasMardenZerosStandalone.lean`](lean/HarmonicFramesPhaseless/GaussLucasMardenZerosStandalone.lean) | 11 Mathlib4 / 11 Standalone | Gauss–Lucas convex-hull theorem & Marden's Steiner inellipse theorem on cubic roots ($f_1 = 3+3i, f_2 = 3+i$, critical res `0.000e0`, focal axis $2a = 4.0$, spread `0.000e0`), complex Rolle boundary counterexample ($e^{2\pi i z}$: $f(0) = f(1) = 1$, yet $\lvert f' \rvert = 2\pi$ everywhere), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PaleyWienerSincSamplingMathlib.lean`](lean/HarmonicFramesPhaseless/PaleyWienerSincSamplingMathlib.lean) + [`PaleyWienerSincSamplingStandalone.lean`](lean/HarmonicFramesPhaseless/PaleyWienerSincSamplingStandalone.lean) | 9 Mathlib4 / 12 Standalone | Whittaker–Shannon–Kotelnikov sinc cardinal orthogonality (`1.418e-16`), Nyquist Dirichlet reconstruction (`1.721e-15` across 200 pts) & exact discrete Parseval energy ($5/8$, err `0.000e0`), sub-Nyquist $f_s = 4 < 2B = 8$ aliasing wall (`0.0` sample diff vs `2.0` midpoint error), `10x10` + `8x8` + `6x6` SOS certs. |
| [`StationaryPhaseOscillatoryMathlib.lean`](lean/HarmonicFramesPhaseless/StationaryPhaseOscillatoryMathlib.lean) + [`StationaryPhaseOscillatoryStandalone.lean`](lean/HarmonicFramesPhaseless/StationaryPhaseOscillatoryStandalone.lean) | 4 Mathlib4 / 9 Standalone | Riemann–Lebesgue $O(\lambda^{-1})$ linear oscillatory decay & Kelvin $O(\lambda^{-1/2})$ quadratic stationary-phase asymptotics at $\lambda = 400$, degenerate cubic Airy caustic $O(\lambda^{-1/3})$ boundary counterexample ($\phi''(0) = 0$, exceeding linear decay by $> 41\times$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`GaborFrameBalianLowObstructionMathlib.lean`](lean/HarmonicFramesPhaseless/GaborFrameBalianLowObstructionMathlib.lean) + [`GaborFrameBalianLowObstructionStandalone.lean`](lean/HarmonicFramesPhaseless/GaborFrameBalianLowObstructionStandalone.lean) | 5 Mathlib4 / 9 Standalone | Discrete Gabor frame on $\mathbb{C}^{64}$ ($4\times$ oversampled $a=4,b=4$: $A=3.970, B=4.030, \kappa=1.015$, dual recon err `2.22e-16`), critical-sampling ($a=8,b=8, R=1$) Balian–Low Zak zero obstruction wall ($\lvert Z[g](4,4)\rvert = 1.64\text{e-}16$, $A_{\text{crit}} = 2.44\text{e-}17$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HaarMultiresolutionWaveletMathlib.lean`](lean/HarmonicFramesPhaseless/HaarMultiresolutionWaveletMathlib.lean) + [`HaarMultiresolutionWaveletStandalone.lean`](lean/HarmonicFramesPhaseless/HaarMultiresolutionWaveletStandalone.lean) | 12 Mathlib4 / 18 Standalone | Orthonormal Haar MRA fast wavelet transform ($N=64$ Parseval err `3.98e-13`, inverse recon `4.00e-15`, step jump sparse in `7/64` coeffs, constant detail `0.000e0`), 1-vanishing-moment wall ($\int t\psi(t)\,dt = -1/4 \ne 0$, 8-term staircase RMS `0.0413` on $t^2$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`JohnsonLindenstraussEmbedMathlib.lean`](lean/HarmonicFramesPhaseless/JohnsonLindenstraussEmbedMathlib.lean) + [`JohnsonLindenstraussEmbedStandalone.lean`](lean/HarmonicFramesPhaseless/JohnsonLindenstraussEmbedStandalone.lean) | 9 Mathlib4 / 14 Standalone | Johnson–Lindenstrauss Rademacher embedding across `66` pairs in $\mathbb{R}^{128}$ (exact $H_{128}$ isometry err `9.99e-16`, monotone distortion decay `k=64->0.392, 256->0.242, 512->0.154`), sub-critical $k=2$ dimension-collapse wall (`max_eps = 2.0258`, `13.13x` worse), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BonamiBecknerHypercontractMathlib.lean`](lean/HarmonicFramesPhaseless/BonamiBecknerHypercontractMathlib.lean) + [`BonamiBecknerHypercontractStandalone.lean`](lean/HarmonicFramesPhaseless/BonamiBecknerHypercontractStandalone.lean) | 9 Mathlib4 / 14 Standalone | Bonami–Beckner $(2 \to 4)$ Boolean hypercontractivity on $\lbrace -1, +1 \rbrace^4$ ($\rho_c = 1/\sqrt{3}$: `0/6` viols, `max_ratio = 1.0000`, Walsh Parseval err `8.88e-16`), super-critical noise ($\rho = 0.90$) Dirac violation wall (`ratio = 1.629025 > 1`, err `0.000e0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PronyExponentialSpectralMathlib.lean`](lean/HarmonicFramesPhaseless/PronyExponentialSpectralMathlib.lean) + [`PronyExponentialSpectralStandalone.lean`](lean/HarmonicFramesPhaseless/PronyExponentialSpectralStandalone.lean) | 8 Mathlib4 / 15 Standalone | Prony 2-pole exponential super-resolution from 4 samples (`pole_err = 7.55e-15`, `amp_err = 1.33e-14`, Hankel $\det = c_1 c_2 (z_1-z_2)^2 = 0.27$ err `4.44e-16`), coalescing-poles ($\Delta z = 10^{-4}$) ill-conditioned wall (`det` collapses `9e6x` to `3e-8`, `2.38e6x` noise amplification), `10x10` + `8x8` + `6x6` SOS certs. |
| [`KhintchineRademacherMomentMathlib.lean`](lean/HarmonicFramesPhaseless/KhintchineRademacherMomentMathlib.lean) + [`KhintchineRademacherMomentStandalone.lean`](lean/HarmonicFramesPhaseless/KhintchineRademacherMomentStandalone.lean) | 8 Mathlib4 / 12 Standalone | Khintchine–Haagerup Rademacher $L^p$ moment equivalence (exact $A_1 = 1/\sqrt{2}$ saturation err `1.11e-16`, `0/4` viols, $\max r_4 = 1.2878 \le 3^{1/4}$, $L^2$ err `0.000e0`), $L^\infty$ non-equivalence wall ($\lVert S \rVert_\infty / \lVert a \rVert_2 = \sqrt{8} = 2.8284$ err `4.44e-16`, $O(\sqrt{n})$ divergence), `10x10` + `8x8` + `6x6` SOS certs. |
| [`RemezEquioscillationChebyshevMathlib.lean`](lean/HarmonicFramesPhaseless/RemezEquioscillationChebyshevMathlib.lean) + [`RemezEquioscillationChebyshevStandalone.lean`](lean/HarmonicFramesPhaseless/RemezEquioscillationChebyshevStandalone.lean) | 9 Mathlib4 / 14 Standalone | Chebyshev equioscillation & Remez minimax exchange ($E_5(x^6) = 1/32$ err `0.000e0`; degree-4 minimax for $e^x$ attains `E4 = 0.0005467`, de la Vallée Poussin gap `4.44e-16`), Taylor (`18.20x` worse) & Legendre $L^2$ (`2.21x` worse) $L^\infty$ suboptimality walls, `10x10` + `8x8` + `6x6` SOS certs. |
| [`HardyLittlewoodMaximalMathlib.lean`](lean/HarmonicFramesPhaseless/HardyLittlewoodMaximalMathlib.lean) + [`HardyLittlewoodMaximalStandalone.lean`](lean/HarmonicFramesPhaseless/HardyLittlewoodMaximalStandalone.lean) | 9 Mathlib4 / 12 Standalone | Hardy–Littlewood centered maximal operator (Vitali weak-$(1,1)$ `0/25` viols, `max_C = 0.980 <= 2`; strong-$(2,2)$ `1.212`; exact $M(\delta_0)(k) = 1/(2\lvert k\rvert + 1)$ err `0.000e0`), $L^1$ non-integrability wall ($\lVert M\delta_0 \rVert_1$ diverges logarithmically `3.797 -> 6.513 -> 9.282`, step $\approx \ln 16$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`SlepianProlateWavefunctionMathlib.lean`](lean/HarmonicFramesPhaseless/SlepianProlateWavefunctionMathlib.lean) + [`SlepianProlateWavefunctionStandalone.lean`](lean/HarmonicFramesPhaseless/SlepianProlateWavefunctionStandalone.lean) | 6 Mathlib4 / 8 Standalone | Slepian–Landau–Pollak DPSS time–bandwidth concentration ($N=24, W=1/6 \implies 2WN=8$: Grünbaum commutator `3.19e-14`, `tr_err = 2.84e-14`, `lam0 = 1.000000`, step plunge `0.7052 -> 0.2937`), $K=14 > 2WN$ Shannon leakage wall (`lam13 = 1.34e-6`, `99.9999%` leakage, `746,992x` collapse), `10x10` + `8x8` + `6x6` SOS certs. |
| [`EspritSubspaceFrequencyMathlib.lean`](lean/HarmonicFramesPhaseless/EspritSubspaceFrequencyMathlib.lean) + [`EspritSubspaceFrequencyStandalone.lean`](lean/HarmonicFramesPhaseless/EspritSubspaceFrequencyStandalone.lean) | 5 Mathlib4 / 11 Standalone | ESPRIT rotational-invariance subspace super-resolution ($M=8, f=0.20, 0.24$, `3.125x` below Rayleigh $1/8$: `freq_err = 3.33e-16`, `uc_err = 1.78e-15`), Rayleigh DFT periodogram merge wall (`1` unresolved lobe at `0.2192`, `dft_err = 0.0208`, `6.24e13x` sharper), `10x10` + `8x8` + `6x6` SOS certs. |
| [`CesaroFejerSummabilityMathlib.lean`](lean/HarmonicFramesPhaseless/CesaroFejerSummabilityMathlib.lean) + [`CesaroFejerSummabilityStandalone.lean`](lean/HarmonicFramesPhaseless/CesaroFejerSummabilityStandalone.lean) | 5 Mathlib4 / 8 Standalone | Fejér–Cesàro non-negative kernel Fourier summability ($K_N \ge 0$, `0.000e0` overshoot, exact $L^1$ unit norm), Dirichlet Wilbraham–Gibbs overshoot wall (`+17.93%` ringing, negative kernel lobe `-14.13`, Lebesgue constant `2.6813`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HilbertTransformKramersMathlib.lean`](lean/HarmonicFramesPhaseless/HilbertTransformKramersMathlib.lean) + [`HilbertTransformKramersStandalone.lean`](lean/HarmonicFramesPhaseless/HilbertTransformKramersStandalone.lean) | 8 Mathlib4 / 10 Standalone | Hilbert transform, Hardy $H^2$ causality & Kramers–Kronig dispersion (`iso_err = 7.11e-15`, $\mathcal{H}^2 = -I$ `2.74e-14`, `hardy_neg = 0.000e0`, Lorentzian KK err `2.78e-16`), $L^\infty$ indicator jump blowup wall (`9.016x` $\lVert f \rVert_\infty$ at $\delta = 10^{-12}$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BanachSteinhausUniformMathlib.lean`](lean/HarmonicFramesPhaseless/BanachSteinhausUniformMathlib.lean) + [`BanachSteinhausUniformStandalone.lean`](lean/HarmonicFramesPhaseless/BanachSteinhausUniformStandalone.lean) | 5 Mathlib4 / 7 Standalone | Banach–Steinhaus uniform boundedness on $C(\mathbb{T})$ (Fejér uniform norm `1` err `7.77e-15` vs Lebesgue growth `2.138 -> 3.799`), unbounded-norm Fourier resonance wall ($\lvert S_{512}(f_{512})(0)\rvert = 3.7993$, `100.0%` of $L_{512}$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`BernsteinMarkovPolyIneqMathlib.lean`](lean/HarmonicFramesPhaseless/BernsteinMarkovPolyIneqMathlib.lean) + [`BernsteinMarkovPolyIneqStandalone.lean`](lean/HarmonicFramesPhaseless/BernsteinMarkovPolyIneqStandalone.lean) | 10 Mathlib4 / 13 Standalone | Bernstein trigonometric (`ratio = 0.536 <= 1`) & Markov Brothers algebraic inequalities ($T_n'(1) = n^2$ across $n=4,8,12,16$ err `0.000e0`), boundary $n^2$ wall ($T_{16}'(1) = 256$ outperforms interior $O(n)$ by exact `16.0x`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`RiemannLebesgueOscillatoryMathlib.lean`](lean/HarmonicFramesPhaseless/RiemannLebesgueOscillatoryMathlib.lean) + [`RiemannLebesgueOscillatoryStandalone.lean`](lean/HarmonicFramesPhaseless/RiemannLebesgueOscillatoryStandalone.lean) | 10 Mathlib4 / 10 Standalone | Riemann–Lebesgue oscillatory decay hierarchy ($C^\infty$ spectral `1.091e-16`, BV step $O(1/\omega)$ `err = 7.98e-12`, $C^0$ tent $O(1/\omega^2)$ `err = 6.98e-13`), non-$L^1$ Dirac measure $\delta_0$ wall (flat Fourier magnitude `1.0000` at $\omega = 1001$, `500.50x` non-decay), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HausdorffYoungFourierMathlib.lean`](lean/HarmonicFramesPhaseless/HausdorffYoungFourierMathlib.lean) + [`HausdorffYoungFourierStandalone.lean`](lean/HarmonicFramesPhaseless/HausdorffYoungFourierStandalone.lean) | 8 Mathlib4 / 9 Standalone | Hausdorff–Young & Babenko–Beckner sharp Fourier inequality ($p = 4/3, q = 4$: exact Gaussian saturation $A_{4/3} = 0.936687$, `beckner_err = 3.331e-16`, `sinc` strict gap `0.0331`), super-quadratic $p = 4 > 2$ wall (`wall_p4_ratio = 3.3951` violates boundedness), `10x10` + `8x8` + `6x6` SOS certs. |
| [`YoungConvInequalityMathlib.lean`](lean/HarmonicFramesPhaseless/YoungConvInequalityMathlib.lean) + [`YoungConvInequalityStandalone.lean`](lean/HarmonicFramesPhaseless/YoungConvInequalityStandalone.lean) | 10 Mathlib4 / 11 Standalone | Young's convolution inequality and sharp Beckner–Brascamp–Lieb Gaussian constant ($C_{4/3,4/3,2} = 2/3^{3/4} = 0.877383$, `beckner_err = 2.33e-15`, non-Gaussian `0.7096`, $L^1 \ast L^2$ err `8.88e-16`), violated-exponent $L^2 \ast L^2 \to L^2$ scaling counterexample (`0.8165 -> 81.65`, `100.0x` growth), `10x10` + `8x8` + `6x6` SOS certs. |
| [`WienerTauberianConvMathlib.lean`](lean/HarmonicFramesPhaseless/WienerTauberianConvMathlib.lean) + [`WienerTauberianConvStandalone.lean`](lean/HarmonicFramesPhaseless/WienerTauberianConvStandalone.lean) | 9 Mathlib4 / 10 Standalone | Wiener Tauberian theorem and circulant spectral invertibility on $\mathbb{Z}_{32}$ (Poisson kernel $r = 1/2$ non-vanishing spectrum $\in [1/3, 3]$, exact Wiener inverse `inv_err = 5.55e-16`), 4-point boxcar spectral-nullspace boundary (`3` zero modes at $k \in \lbrace 8,16,24\rbrace$), `10x10` + `8x8` + `6x6` SOS certs. |
| [`HardyTauberianAbelMathlib.lean`](lean/HarmonicFramesPhaseless/HardyTauberianAbelMathlib.lean) + [`HardyTauberianAbelStandalone.lean`](lean/HarmonicFramesPhaseless/HardyTauberianAbelStandalone.lean) | 10 Mathlib4 / 10 Standalone | Abel limit theorem and Hardy–Littlewood Tauberian condition (alternating harmonic series `abel_err = 1.11e-15`, `leib_viols = 0`), non-Tauberian Grandi series boundary (radial limit $1/2$ `grandi_err = 3.11e-15` with persistent unit oscillation `grandi_osc = 1`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`PeterWeylCompactGroupMathlib.lean`](lean/HarmonicFramesPhaseless/PeterWeylCompactGroupMathlib.lean) + [`PeterWeylCompactGroupStandalone.lean`](lean/HarmonicFramesPhaseless/PeterWeylCompactGroupStandalone.lean) | 10 Mathlib4 / 10 Standalone | Peter–Weyl theorem and Weyl integration on $SU(2)$ (`36/36` spin-character Haar orthonormality pairs `orth_err = 4.66e-15`, Clebsch–Gordan $\chi_1^2 = \chi_0 + \chi_1 + \chi_2$ `cg_err = 3.39e-13`), flat-measure boundary (`flat_01 = 1.0`, `flat_11 = 3.0`), `10x10` + `8x8` + `6x6` SOS certs. |
| [`LittlewoodPaleyDyadicMathlib.lean`](lean/HarmonicFramesPhaseless/LittlewoodPaleyDyadicMathlib.lean) + [`LittlewoodPaleyDyadicStandalone.lean`](lean/HarmonicFramesPhaseless/LittlewoodPaleyDyadicStandalone.lean) | 10 Mathlib4 / 9 Standalone | Littlewood–Paley dyadic square function equivalence on $\mathbb{Z}_{64}$ (`recon_err = 2.18e-14`, `parseval_err = 1.33e-15`, `l4_ratio = 1.2038`), non-dyadic single-mode Dirichlet slicing boundary (`single_blowup = 2.1324`), `10x10` + `8x8` + `6x6` SOS certs. |

---

## Reproducing All Checks

```bash
cd harmonic-frames-and-phaseless-recovery
./verify.sh
```

Or individually:
- **Standalone Zero-Mathlib Lean 4 modules (Lean 4.36+):**
```bash
lean lean/HarmonicFramesPhaseless/HarmonicETFStandalone.lean
lean lean/HarmonicFramesPhaseless/FusionSubspaceFrameStandalone.lean
lean lean/HarmonicFramesPhaseless/PhaseRetrievalStandalone.lean
lean lean/HarmonicFramesPhaseless/BispectrumMraStandalone.lean
lean lean/HarmonicFramesPhaseless/LorentzianSparsifierStandalone.lean
lean lean/HarmonicFramesPhaseless/DppSubmodularStandalone.lean
lean lean/HarmonicFramesPhaseless/LatticeVoronoiCvpStandalone.lean
lean lean/HarmonicFramesPhaseless/OctonionMoufangStandalone.lean
lean lean/HarmonicFramesPhaseless/CyclotomicNttLweStandalone.lean
lean lean/HarmonicFramesPhaseless/GroupTestingRipStandalone.lean
lean lean/HarmonicFramesPhaseless/GaloisLfsrFrobeniusStandalone.lean
lean lean/HarmonicFramesPhaseless/ChebyshevSpectralRungeStandalone.lean
lean lean/HarmonicFramesPhaseless/LevinsonToeplitzSzegoStandalone.lean
lean lean/HarmonicFramesPhaseless/MinkowskiLatticePackingStandalone.lean
lean lean/HarmonicFramesPhaseless/GaussLegendreQuadratureStandalone.lean
lean lean/HarmonicFramesPhaseless/GershgorinBrauerOvalsStandalone.lean
lean lean/HarmonicFramesPhaseless/NyquistParsevalAliasingStandalone.lean
lean lean/HarmonicFramesPhaseless/HouseholderQrLauchliStandalone.lean
lean lean/HarmonicFramesPhaseless/HeisenbergGaborUncertaintyStandalone.lean
lean lean/HarmonicFramesPhaseless/HilbertLegendreOrthogStandalone.lean
lean lean/HarmonicFramesPhaseless/WeylPerturbationPseudospectrumStandalone.lean
lean lean/HarmonicFramesPhaseless/GibbsFejerFourierStandalone.lean
lean lean/HarmonicFramesPhaseless/LegendreGaussLobattoCollocationStandalone.lean
lean lean/HarmonicFramesPhaseless/GramSchmidtCgsMgsStandalone.lean
lean lean/HarmonicFramesPhaseless/KramersKronigHilbertStandalone.lean
lean lean/HarmonicFramesPhaseless/GaussLucasMardenZerosStandalone.lean
lean lean/HarmonicFramesPhaseless/PaleyWienerSincSamplingStandalone.lean
lean lean/HarmonicFramesPhaseless/StationaryPhaseOscillatoryStandalone.lean
lean lean/HarmonicFramesPhaseless/GaborFrameBalianLowObstructionStandalone.lean
lean lean/HarmonicFramesPhaseless/HaarMultiresolutionWaveletStandalone.lean
lean lean/HarmonicFramesPhaseless/JohnsonLindenstraussEmbedStandalone.lean
lean lean/HarmonicFramesPhaseless/BonamiBecknerHypercontractStandalone.lean
lean lean/HarmonicFramesPhaseless/PronyExponentialSpectralStandalone.lean
lean lean/HarmonicFramesPhaseless/KhintchineRademacherMomentStandalone.lean
lean lean/HarmonicFramesPhaseless/RemezEquioscillationChebyshevStandalone.lean
lean lean/HarmonicFramesPhaseless/HardyLittlewoodMaximalStandalone.lean
lean lean/HarmonicFramesPhaseless/SlepianProlateWavefunctionStandalone.lean
lean lean/HarmonicFramesPhaseless/EspritSubspaceFrequencyStandalone.lean
lean lean/HarmonicFramesPhaseless/CesaroFejerSummabilityStandalone.lean
lean lean/HarmonicFramesPhaseless/HilbertTransformKramersStandalone.lean
lean lean/HarmonicFramesPhaseless/BanachSteinhausUniformStandalone.lean
lean lean/HarmonicFramesPhaseless/BernsteinMarkovPolyIneqStandalone.lean
lean lean/HarmonicFramesPhaseless/RiemannLebesgueOscillatoryStandalone.lean
lean lean/HarmonicFramesPhaseless/HausdorffYoungFourierStandalone.lean
lean lean/HarmonicFramesPhaseless/YoungConvInequalityStandalone.lean
lean lean/HarmonicFramesPhaseless/WienerTauberianConvStandalone.lean
lean lean/HarmonicFramesPhaseless/HardyTauberianAbelStandalone.lean
lean lean/HarmonicFramesPhaseless/PeterWeylCompactGroupStandalone.lean
lean lean/HarmonicFramesPhaseless/LittlewoodPaleyDyadicStandalone.lean
```
- **Full Mathlib4 v4.36.0 build:**
```bash
lake exe cache get
lake build
```

---

## Detailed Specifications

Full derivations, boundary analyses, and numerical verification tables are documented in [`docs/`](docs/).
