# Twistor Quantum Gravity — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4** formalizations (`0 sorry`, `0 admit`, `0 native_decide`, zero custom axioms, clean `#print axioms` across all 4 modules) and zero-dependency **Pure-Rust (`-O`)** numerical verifiers covering the four foundational pillars of Twistor Quantum Gravity:

| Pillar | Lean 4 Module | Theorems | Pure-Rust (`-O`) Verifier |
| :--- | :--- | :---: | :--- |
| **1. UV Completion, Loop Finiteness & Asymptotic Safety** | [`UVCompletionAsymptoticSafety.lean`](lean/TwistorQuantumGravity/UVCompletionAsymptoticSafety.lean) | **31** | [`uv_completion_verifier.rs`](verification/src/bin/uv_completion_verifier.rs) |
| **2. Superposition of Geometries & Indefinite Causal Order** | [`SuperpositionIndefiniteCausalOrder.lean`](lean/TwistorQuantumGravity/SuperpositionIndefiniteCausalOrder.lean) | **37** | [`superposition_ico_verifier.rs`](verification/src/bin/superposition_ico_verifier.rs) |
| **3. Black-Hole Microstates, Unitary Page Curve & Interior Bounce** | [`BlackHoleUnitarityBounce.lean`](lean/TwistorQuantumGravity/BlackHoleUnitarityBounce.lean) | **31** | [`black_hole_unitarity_verifier.rs`](verification/src/bin/black_hole_unitarity_verifier.rs) |
| **4. Falsifiable Phenomenology & Empirical Constraint Survival** | [`FalsifiablePhenomenologyAudit.lean`](lean/TwistorQuantumGravity/FalsifiablePhenomenologyAudit.lean) | **36** | [`phenomenology_audit_verifier.rs`](verification/src/bin/phenomenology_audit_verifier.rs) |
| **Total** | **4 Standalone Modules** | **135** | **4 Zero-Dependency Binaries** |

---

## Pillar 1 — UV Completion, Loop Finiteness & Asymptotic Safety (`31` Theorems)

- **Ghost-Free Entire-Function Twistor Propagator & $Lw_{1+\infty}$ Ward Cancellation:**
  - Proves the Stelle partial-fraction Ostrogradsky spin-2 ghost obstruction (`r_gh = -1 < 0`) vs. even entire-function `Ein(z²)` form factors (`w(-z) = w(z) ≥ 0`) preserving exact IR Einstein residue (`e^{-H(0)} = 1`) and Tomboulis–Modesto multi-loop super-renormalizability across both `L ≥ 2, a ≥ 3` and `L ≥ 3, a ≥ 2`.
  - Proves exact algebraic $Lw_{1+\infty}$ chiral Ward cancellation of the 2-loop Goroff–Sagnotti $C^3$ counterterm (`c_3* = 0`), with Pure-Rust `-O` 2-loop tail collapsing to `5.56e-96`, `1.000000` pole (ghost residue `0.0`), and timelike decay `3.95e-9` at `z = -25`.
- **Wetterich FRG Reuter–Twistor Fixed Point:**
  - Proves exact `η_N = -2` at any non-Gaussian fixed point, Litim `d = 4` `B₁(0) < 0` sign law, Routh–Hurwitz UV-attractive spiral stability (`θ_{1,2} = 1.475 ± 3.043i`), Goroff–Sagnotti UV irrelevance (`θ_{C³} = -22.98 < 0`), continuous & finite-step Cayley symplectic RG conservation, and `6×6` Lyapunov SOS coercivity.
- **Arbitrary `N`-Channel EFThedron Positivity, Constructive Ghost Detection & Resurgence:**
  - Proves **arbitrary `N`-channel** EFThedron Hankel PSD (`efthedron_general_N_channel_hankel_psd`), **arbitrary `N`-channel constructive Lagrange-annihilator fail-closed ghost detection** (`efthedron_general_N_channel_lagrange_ghost_witness`, rejecting `10/10` hostile ghost/acausal models in Rust), exact 2×2 Cauchy–Schwarz & 3×3 Vandermonde-squared Hankel determinants, `[12,6,3]` channel code `d_min = 3` via kernel `decide`, and Conformal Borel–Padé `[2/2]` resurgence.

## Pillar 2 — Quantum Superposition of Geometries & Indefinite Causal Order (`37` Theorems)

- **Gravitational Quantum Switch & Paradox-Free Process Matrix:**
  - Proves exact left and right operator unitarity (`U_GQS† U_GQS = I = U_GQS U_GQS†`) over an abstract `*-algebra` with zero axioms, branch reality (`Im = 0`), gravitational proper-time reversal, classical decoherence recovery (`V = 0`), non-vacuous strict Bell-type causal witness violation (`gravitational_bell_causal_witness_strict_violation` + explicit satisfiability witness `d = 100, s = 141`), ZCPB CHSH threshold, and convex paradox-free normalization.
- **Lorentzian Picard–Lefschetz Path Integral & Conformal-Factor Cure:**
  - Proves Euclidean wrong-sign conformal blowup (`euclidean_conformal_wrong_sign_divergence`) vs. simultaneous opposite-angle Lorentzian thimble decay (`q = e^{-iπ/4} s`, `z = e^{+iπ/4} u`), monotone Morse descent, exact Cauchy–Riemann constant phase (`dφ/du = 0`), quartic anti-Stokes wedge simultaneous decay, and conjugate partition-function positivity.
- **BMV Gravitational Entanglement vs. Classical LOCC / Schrödinger–Newton Impossibility:**
  - Proves exact zero concurrence for product states, arbitrary-ensemble PPT PSD (`classical_locc_gravity_ppt_zero_negativity`), exact classical CHSH ceiling (`|S| ≤ 2`), vs. quantized BMV strict concurrence, **exact `-1/2` partial-transpose eigenvector equation `(4 ρ^{T_B}) w = -2 w`** (`w^T (4 ρ^{T_B}) w = -8 < 0`), `2× 6×6` SOS Gram certificates, and systematic `[12,6,3]` branch code `d_min ≥ 3`.

## Pillar 3 — Black-Hole Microstates, Unitary Page Curve & Interior Bounce (`31` Theorems)

- **Exact $SU(2)$ Horizon Microstates & Universal Catalan Gauss-Law Closure:**
  - Proves **universal all-`k` Pascal absorption and Catalan Gauss-law closure** (`catalan_gauss_closure_universal_all_k`: `∀ k : Nat, (k + 1) * (C(2k, k) - C(2k, k + 1)) = C(2k, k)`), strict `SU(2)` suppression over ungauged `U(1)` states (explaining the `-3/2 ln A` log correction), Bekenstein–Hawking area monotonicity & binary merger area theorem, minimum spin-1/2 Casimir area gap, and Barbero–Immirzi calibration.
- **QES Island Unitary Page Curve, Universal SA/AL/SSA & Hayden–Preskill:**
  - Proves exact unitarity `S(0) = S(N) = 0`, time-reversal symmetry, Page peak at `t = N/2`, strict post-Page dominance over Hawking's monotonic curve, **universal Subadditivity, Araki–Lieb triangle, and Strong Subadditivity directly from `qesPage`** (`qes_page_universal_sa_al_ssa`), Hayden–Preskill monogamy & exponential `4^m = 2^{2m}` decoupling, and systematic `[12,6,3]` QEC code `d_min = 3`.
- **Palatial Non-Commutative Hayward Core & Bounce:**
  - Proves exact Hayward Kretschmann polynomial identity, strict positivity for all `y`, **global finiteness `K(r) ≤ 24 / L^4` independent of mass `M`** with exact attainment at `r = 0`, exterior Schwarzschild recovery, Hayward NEC satisfaction & SEC core-violation threshold, bounce throat positivity `R(τ)² ≥ a_0² > 0`, honest Planck-core bounce NEC violation audit, and `2× 6×6` Cholesky SOS certificates.

## Pillar 4 — Falsifiable Phenomenology & Empirical Constraint Survival (`36` Theorems)

- **Window 1 (Gravitational Waves & Statistical Optimality):**
  - Proves chiral SD/ASD birefringence decomposition, exact nonlinear $Lw_{1+\infty}$ Bondi-memory quadratic scaling, geometric ringdown echo series, **universal arbitrary-`N` Cauchy–Schwarz** (`cauchy_schwarz_general_N`), **arbitrary-`N`-band 2×2 Fisher PSD**, **arbitrary-`N`-bin Neyman–Pearson matched-filter optimality**, Cramér–Rao positivity, **expanded-form strict-PD `6×6` SOS Fisher & causality certificates**, systematic `[12,6,3]` template code `d_min ≥ 3`, and general Cayley symplectic conservation.
- **Window 2 (BMV Tabletop Gravity):**
  - Proves exact classical/semiclassical separable product ceiling `|W_BMV| ≤ 1` for both `W_BMV^±`, full arbitrary-mixture LOCC convex ceiling, quantum twistor decoherence threshold `D > √2 - 1`, and maximal quantum violation `|W_BMV| = 3 > 1`.
- **Window 3 (Cosmological Parity-Odd Trispectrum):**
  - Proves tetrahedral volume parity antisymmetry, simultaneous Bose `S_4` invariance and parity-oddness of `V_tet · Vandermonde_4`, exact planar vanishing (zero scalar `f_NL`), and reality + parity-oddness forcing a purely imaginary trispectrum (`Re = 0`).
- **Window 4 (Astrophysical Dispersion & Empirical Survival):**
  - Proves the **$SU(2,2)$ Conformal Zero Linear Dispersion Theorem (`c_1 = 0`)**, exact `0` linear GRB time-of-flight lag (100% Fermi-LAT GRB 090510 survival), empirical refutation of naive linear Planck-scale LIV (`E_QG1 > 7.6 E_P`), and `> 10^{34}` quadratic (`n = 2`) suppression.

---

### Reproducing Verification

```bash
cd twistor-quantum-gravity
./verify.sh
```
