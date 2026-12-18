# Contact Ambitwistor, Symplectic Optics & Algebraic Gravity Identities — Lean 4 + Mathlib4 Background Survey

Machine-checked **Lean 4 + Mathlib4** formalization (**496 public verified theorems** across **26 self-contained modules**) collecting finite-dimensional algebraic, representation-theoretic, and differential-geometric identities drawn from the mathematical-physics literature on twistor obstructions, ambitwistor/light-ray contact geometry, black-hole perturbation theory, de Sitter spin-2 unitarity, S-matrix positivity bounds, and matrix toy models.

---

## Scope, Citations & Limitations (What Lean Does and Does Not Check)

> **Important Scope Disclaimer:**
> 1. **Not an impossibility proof of Penrose's Googly Problem:** "The googly problem" is not a single closed formal statement. Modules 1–5 formalize known finite-dimensional obstructions under **narrow, explicit hypotheses** (exact `SU(4)`/`SU(2,2)` equivariance on a single `ℂℙ³`, polynomial Weyl–Moyal quantization / Groenewold–van Hove rigidity, rigid homogeneity weight arithmetic, and half-flat real-Lorentzian curvature collapse). Established approaches sit **outside** those hypotheses — notably **Penrose's palatial twistor theory (2015)** (non-commutative twistor algebra dropping exact equivariance), **Mason (2005)** and **Mason–Skinner (2008)** perturbative gravitational twistor actions, and classical linearized helicity `±2` twistor cohomology (**Penrose 1969, 1976**).
> 2. **Not a solution to the Googly Problem:** The real contact ambitwistor space `(𝒩(M), Θ)` studied in Modules 6–8 is the **space of null geodesics (light rays)** of an already-given Lorentzian spacetime `(M, g)` — classical geometry due to **Witten (1978)**, **Isenberg–Yasskin–Green (1978)**, **LeBrun (1983)** (ambitwistor space and the third-order thickening condition `R_{μν} k^μ k^ν = 0`), **Low (1989–2001)** (space of light rays and contact geometry), and **Chernov–Nemirovski (2010)** (Legendrian sky linking and causality). Because the curved spacetime metric `g` is an **input** to `𝒩(M)` (and passing to the real slice sacrifices holomorphy), this does not reconstruct Einstein vacua from free unconstrained holomorphic twistor data.
> 3. **What Lean verifies vs. what Lean does not verify:** Lean 4 checks that every theorem follows deductively from Mathlib4's standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms) *given the exact algebraic definitions stated in each file*. Lean does **not** check the physical modelling assumptions connecting those finite-dimensional algebraic equations, integer `LDL^T` sum-of-squares checks, or toy models to full non-perturbative 4D general relativity or quantum gravity.
> 4. **Background / Literature Formalization:** Modules 9–26 formalize well-known textbook and research identities and simplified finite-dimensional models (Kerr Carter separation, Nariai ceiling `9 M² Λ ≤ 1`, Bousso–Banks de Sitter entropy bounds, Higuchi spin-2 unitarity `m² ≥ 2H²`, Virasoro–Shapiro Legendre positivity, Stieltjes null moments `h_{1/4}(u)`, Phragmén–Lindelöf / Carleman bounds, Jaffe non-localizability integrals, Noether–Skolem derivations of `Mat_n(ℝ)`, BFSS 1-loop spin-structure cancellation `6 + 2 cosh(2x) - 8 cosh(x) = 16 sinh⁴(x/2)`, and Painlevé I / Gevrey-1 Borel resurgence). They should be read as machine-checked mathematical background, not as new solutions to open problems in quantum gravity.

### Primary Literature References
- R. Penrose, *Nonlinear Gravitons and Curved Twistor Theory*, Gen. Relativ. Gravit. **7** (1976) 31–52.
- R. Penrose, *Palatial Twistor Theory and the Twistor Googly Problem*, Phil. Trans. R. Soc. A **373** (2015) 20140237.
- E. Witten, *An Interpretation of Classical Yang–Mills Theory*, Phys. Lett. B **77** (1978) 394–398.
- J. Isenberg, P. B. Yasskin, P. S. Green, *Non-Self-Dual Gauge Fields*, Phys. Lett. B **78** (1978) 462–464.
- C. LeBrun, *Spaces of Complex Null Geodesics in Complex-Riemannian Geometry*, Trans. AMS **278** (1983) 209–231.
- R. J. Low, *The Geometry of the Space of Null Geodesics*, J. Math. Phys. **30** (1989) 809–811; *The Space of Null Geodesics*, Nonlinear Anal. **47** (2001) 3005–3017.
- L. J. Mason, *Global Anti-Self-Dual Yang–Mills Fields in Split Signature and Their Scattering*, J. Reine Angew. Math. **597** (2006) 105–133; L. J. Mason & D. Skinner, *Gravity, Twistors and the MHV Formalism*, Commun. Math. Phys. **294** (2010) 827–862.
- V. Chernov & S. Nemirovski, *Legendrian Links, Causality, and the Low Conjecture*, Geom. Funct. Anal. **19** (2010) 1320–1333.
- A. Higuchi, *Forbidden Mass Range for Spin-2 Field Theory in de Sitter Space-Time*, Nucl. Phys. B **282** (1987) 397–436.
- T. Banks, W. Fischler, S. H. Shenker, L. Susskind, *M Theory as a Matrix Model: A Conjecture*, Phys. Rev. D **55** (1997) 5112.
- A. M. Jaffe, *High-Energy Behavior in Quantum Field Theory, I. Strictly Localizable Fields*, Phys. Rev. **158** (1967) 1454.

---

## Module Inventory (`496` Verified Background & Toy-Model Theorems)

| # | Module | Theorems | Formalized Algebraic / Geometric Content |
| :---: | :--- | :---: | :--- |
| 1 | [`TwistorObstructions.lean`](lean/ContactAmbitwistorGravity/TwistorObstructions.lean) | **12** | Restricted single-`ℂℙ³` algebraic obstructions: `SU(n+1)` exact-equivariance Schur defect, rigid homogeneity weight arithmetic (`2 - 8b ≤ -6`), quartic reality SOS bound, 3-patch `sl(4)` BCH commutator bound. *(Does not apply to non-commutative palatial algebras or non-local twistor actions.)* |
| 2 | [`BiTwistorMHVObstructions.lean`](lean/ContactAmbitwistorGravity/BiTwistorMHVObstructions.lean) | **14** | Bi-twistor MHV homogeneity arithmetic, Schouten & 4-pt Hodges–KLT algebraic identities, Birkhoff–Grothendieck factorization, Ostrogradsky counterexample, 6×6 quadratic SOS checks. |
| 3 | [`AmbitwistorDoublingThickening.lean`](lean/ContactAmbitwistorGravity/AmbitwistorDoublingThickening.lean) | **16** | Linear-algebra core of the LeBrun (1983) 3rd-order ambitwistor thickening (`Φ_{μν} k^μ k^ν = 0 ∀ null k ↔ Φ = 0`), Künneth dimensions, `τ`-real involution & contact 1-form `Θ`, ambitwistor worldsheet central-charge arithmetic. |
| 4 | [`NonCompactSU22KreinObstructions.lean`](lean/ContactAmbitwistorGravity/NonCompactSU22KreinObstructions.lean) | **14** | Exact-equivariance `SU(2,2)`/`SU(p,q)` Schur identities, Wallach Casimir formulas, Krein indefinite-norm counterexample, Levi form indefiniteness on `ℙℕ`. |
| 5 | [`GlobalThickeningAndInteriorHorizon.lean`](lean/ContactAmbitwistorGravity/GlobalThickeningAndInteriorHorizon.lean) | **16** | Multi-line Čech null-diamond algebraic checks, LeBrun `sl(2)` BCH identity, Painlevé–Gullstrand & Kruskal–Szekeres coordinate identities, Vaidya redshift inequality. |
| 6 | [`RealSymplecticLegendrianDiamond.lean`](lean/ContactAmbitwistorGravity/RealSymplecticLegendrianDiamond.lean) | **22** | Finite-dimensional real-symplectic algebra: Petrov discriminant factorization, degree-≤2 metaplectic Poisson closure, Cayley symplectic map preservation `MᵀJM = J`, Legendrian Gram positivity, Hankel SOS checks. |
| 7 | [`ContactAmbitwistorReduction.lean`](lean/ContactAmbitwistorGravity/ContactAmbitwistorReduction.lean) | **16** | Dimensional accounting of null symplectic-to-contact reduction (`8 - 3 = 5`, Low 1989), `Sp(4, ℝ)` Sachs screen Wronskian conservation, `r = 3M` photon-sphere Reeb orbit algebra, Regge–Wheeler barrier identity `Q_{L,s}(3) = 2(1-s²)`. |
| 8 | [`RealSymplecticGravityDynamics.lean`](lean/ContactAmbitwistorGravity/RealSymplecticGravityDynamics.lean) | **22** | Explicit 4×4 real Majorana representation of `sp(4, ℝ) ≅ so(3, 2)` & Inönü–Wigner contraction, Cayley conservation, Bel–Robinson & Hankel SOS checks, tortoise-coordinate derivative. |
| 9 | [`CausalHyperbolicitySingularity.lean`](lean/ContactAmbitwistorGravity/CausalHyperbolicitySingularity.lean) | **18** | Lower-triangular Goursat forward-march invertibility, 5D Legendrian Gram non-degeneracy across focal caustics, Kasner Kretschmann algebraic identity, Hayward `κ_- > κ_+` surface-gravity inequality, Raychaudhuri NEC/ANEC check. |
| 10 | [`QuantumGravityUVBounds.lean`](lean/ContactAmbitwistorGravity/QuantumGravityUVBounds.lean) | **18** | Central-charge arithmetic for 4D ambitwistor models, Gepner Diophantine counting, Virasoro–Shapiro Level 2–4 Legendre positivity checks, CEMZ Shapiro bound algebra, rank-6 SOS certificates. |
| 11 | [`KerrSymplecticObservables.lean`](lean/ContactAmbitwistorGravity/KerrSymplecticObservables.lean) | **18** | Kerr (`a ≠ 0`) Carter separation algebra, equatorial photon-ring Lyapunov identity, superradiance window & `Ω_H` monotonicity, Cauchy `κ_- > κ_+`, logarithmic echo-delay monotonicity, SOS certificates. |
| 12 | [`GravitationalBootstrapAndInterferometry.lean`](lean/ContactAmbitwistorGravity/GravitationalBootstrapAndInterferometry.lean) | **17** | 4D forward Hankel positivity inequalities, spinning `N₂` bracket arithmetic, CEMZ `3/8` linear envelope, `SO⁺(3,1)` boost-invariant causal-diamond area algebra, 3D lens overlap bounds, SOS certificates. |
| 13 | [`DeSitterSymplecticCosmology.lean`](lean/ContactAmbitwistorGravity/DeSitterSymplecticCosmology.lean) | **23** | Explicit 5×5 `so(4,1)` vs `so(3,2)` commutators & `Λ → 0⁺` contraction, 4×4 Majorana impossibility in `(4,1)` signature vs 8×8 Symplectic-Majorana `Cl_{4,1}(ℝ)`, Nariai ceiling `9 M² Λ ≤ 1`, Bousso–Banks entropy inequality, Higuchi `m² ≥ 2H²` algebra. |
| 14 | [`MicroscopicEntropyPhaseTransition.lean`](lean/ContactAmbitwistorGravity/MicroscopicEntropyPhaseTransition.lean) | **19** | Scaling-exponent inequalities comparing `E^(3/4)`, `E`, `E^(2p/(p+1))`, and `E²`, Gibbs integral divergence for `S ∝ E²`, negative microcanonical heat capacity, algebraic crossover identity, SOS certificates. |
| 15 | [`ReggeBlackHoleSmatrixBounds.lean`](lean/ContactAmbitwistorGravity/ReggeBlackHoleSmatrixBounds.lean) | **18** | Forward-limit dispersion moment inequalities for an absorptive disk model, spinning `N₂` sign check `B_4(4) = -4`, Coon Level-2 root `q = √3 - 1`, optical-theorem algebra, SOS certificates. |
| 16 | [`DeSitterMatrixHorizonHamiltonian.lean`](lean/ContactAmbitwistorGravity/DeSitterMatrixHorizonHamiltonian.lean) | **20** | Finite-dim `so(2,1)` trace obstruction, permutation-symmetric toy OTOC bound, algebraic comparison of `n_b² + n_b n_c + n_c² = N²` vs `n_b + n_c = N` against Schwarzschild–de Sitter entropy, SOS certificates. |
| 17 | [`CelestialMellinAndAnomalyBounds.lean`](lean/ContactAmbitwistorGravity/CelestialMellinAndAnomalyBounds.lean) | **18** | Mellin convergence strip inequalities for polynomial vs Gaussian integrands, Virasoro–Shapiro Stirling algebraic cancellations, `Lw_{1+∞}` & `BMS₄` Jacobi identities, KPZ barrier `Q² = (b + b⁻¹)² ≥ 4`, SOS certificates. |
| 18 | [`CrossingSymmetricReggeBlackHole.lean`](lean/ContactAmbitwistorGravity/CrossingSymmetricReggeBlackHole.lean) | **20** | Sheet-II propagator algebra, `S₃` crossing symmetry of triple-channel sums, 6-term exact linear-system closure of `N₀..N₄ = 0`, wavepacket `HasDerivAt` antiderivatives, SOS certificates. |
| 19 | [`FuzzySphereLocalityAndSpin2.lean`](lean/ContactAmbitwistorGravity/FuzzySphereLocalityAndSpin2.lean) | **22** | Fuzzy-`S²` Laplacian `ℓ(ℓ+1)` & Lichnerowicz `ℓ(ℓ+1)-2` algebra, Higuchi `m² = 2H²` gap identity, sub-horizon commutator cancellation on truncated shell models & trace sum rule, SOS certificates. |
| 20 | [`LorentzianMicrocanonicalFeshbach.lean`](lean/ContactAmbitwistorGravity/LorentzianMicrocanonicalFeshbach.lean) | **20** | Finite-rank Feshbach S-matrix unitarity `S†S = I` algebra, Breit–Wigner optical absorption bound, partial-wave unitarity circle, symplectic invariance, SOS certificates. |
| 21 | [`StieltjesMandelstamPhragmenLindelof.lean`](lean/ContactAmbitwistorGravity/StieltjesMandelstamPhragmenLindelof.lean) | **25** | Inductive proof of vanishing polynomial moments for the classical Stieltjes null density `e^{-u^{1/4}} sin(u^{1/4})`, 2-step Phragmén–Lindelöf multiplier `Λ(β) = (1 + cos πβ)⁻¹` at `β = 1/2`, Carleman exponent threshold, SOS certs. |
| 22 | [`SymanzikUnimodularDiffeomorphisms.lean`](lean/ContactAmbitwistorGravity/SymanzikUnimodularDiffeomorphisms.lean) | **21** | Exact finite-`N` matrix commutator Jacobi, telescoping Berezin–Toeplitz / Symanzik `O(1/N^{2K+2})` rational identities, Noether–Skolem proof that all derivations of `Mat_n(ℝ)` are inner and traceless, Leibniz defect algebra, SOS certs. |
| 23 | [`MicroscopicMatrixETHDerivation.lean`](lean/ContactAmbitwistorGravity/MicroscopicMatrixETHDerivation.lean) | **22** | Toy-model ETH variance scaling algebra (`D_B⁻¹`), Fermi Golden Rule cancellation, Feshbach unitarity, Page entropy algebraic bounds, SOS certificates. |
| 24 | [`LargeNOperatorContinuumLimit.lean`](lean/ContactAmbitwistorGravity/LargeNOperatorContinuumLimit.lean) | **22** | `Filter.Tendsto` large-`N` limits of truncated boost-anomaly and conformal Leibniz-defect sequences, Inönü–Wigner contraction `R_N → ∞` scaling algebra, shrinking Higuchi interval, SOS certificates. |
| 25 | [`HyperfunctionJaffeSmatrixBounds.lean`](lean/ContactAmbitwistorGravity/HyperfunctionJaffeSmatrixBounds.lean) | **21** | Herglotz/Nevanlinna power-law exponent bound `p ≤ 1`, Stirling cancellation algebra, Virasoro–Shapiro low-level Legendre positivity, Jaffe localizability integral dichotomy `σ = 2β`, SOS certificates. |
| 26 | [`MatrixGravitonBorelResurgence.lean`](lean/ContactAmbitwistorGravity/MatrixGravitonBorelResurgence.lean) | **22** | Exact BFSS 1-loop spin-structure identity `6 + 2 cosh(2x) - 8 cosh(x) = 16 sinh⁴(x/2) ≥ 0`, `(2,6,8)` balance uniqueness, Abel & `T⁶` Green's-function algebra, Gevrey-1 `(2g)!` divergence (`R = 0`), Painlevé I recursion, SOS certificates. |
| | **Total** | **496** | **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms (standard Mathlib4 axioms only).** |

---

## Reproducing Verification

```bash
cd contact-ambitwistor-symplectic-gravity
./verify.sh
```

Or with Lake directly:

```bash
lake exe cache get
lake build
```
