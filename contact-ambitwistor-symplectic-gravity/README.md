# Contact Ambitwistor & Real-Symplectic Gravity — Formal Lean 4.36.0 + Mathlib4 Verification Suite

Machine-checked **Lean 4.36.0 + Mathlib4** formalization (**226 public verified theorems** across **13 self-contained modules**) establishing:

1. **Exhaustive Single-Twistor & Escape-Hatch Obstruction Bounds** (`TwistorObstructions`, `BiTwistorMHVObstructions`, `AmbitwistorDoublingThickening`, `NonCompactSU22KreinObstructions`, `GlobalThickeningAndInteriorHorizon`):
   - Universal `SU(n+1)` and non-compact `SU(2,2)` / `SU(p,q)` Schur quantization no-go theorems across all real Bargmann–Wallach weights `κ ∈ ℝ`, `L_∞` homogeneity rigidity, quartic Nijenhuis–reality SOS walls, bi-twistor Hodges–KLT & Birkhoff–Grothendieck jumping-line bounds, 3rd-order ambitwistor formal thickenings `𝔸_(3)`, LeBrun `sl(2)` BCH obstructions, and Painlevé–Gullstrand / Kruskal–Szekeres / Vaidya black-hole interior trapping.
2. **Real-Symplectic Contact Ambitwistor & Legendrian-Diamond Architecture** (`RealSymplecticLegendrianDiamond`, `ContactAmbitwistorReduction`, `RealSymplecticGravityDynamics`):
   - Exact Marsden–Weinstein null symplectic-to-contact reduction `T*_null M → ℙ T*_null M → (𝒩(M), Θ) ≅ ℙ𝔸^ℝ`, `Sp(4, ℝ)` Sachs optical screen Wronskian conservation, Legendrian sky Reeb-chord causal linking, `r = 3M` closed Reeb orbit factorization, explicit 4×4 real Majorana Clifford representation of `sp(4, ℝ) ≅ so(3, 2)` and MacDowell–Mansouri–Holst Inönü–Wigner contraction, polarized vs. curved Groenewold–Van Hove Moyal dichotomy, and Osterwalder–Schrader reflection positivity & Stieltjes–Hankel EFT moment bounds.
3. **Classical Hyperbolicity, Singularity Walls & Quantum-Gravity UV Boundaries** (`CausalHyperbolicitySingularity`, `QuantumGravityUVBounds`):
   - Causally-ordered double-null Goursat propagator strict positive definiteness, 5D Legendrian caustic lift non-degeneracy, BKL/Kasner Kretschmann tidal billiards, Hayward Cauchy-horizon mass inflation & NEC/SEC dichotomy, spherical Raychaudhuri bounce NEC/ANEC obstruction, complete 4D RNS Type II Gepner Diophantine classification, Monster `c = 24` polar tachyon & Griess spin-2 obstruction, CEMZ superluminal Shapiro advance bound, 4D Virasoro–Shapiro Legendre partial-wave positivity through Level 4 (`J ≤ 6`), Horowitz–Polchinski string-to-black-hole correspondence, and full rank-6 integer `LDL^T` SOS unitarity certificates.
4. **Rotating Kerr Observables, 4D S-Matrix Bootstrap / Interferometry & 4D de Sitter Cosmology** (`KerrSymplecticObservables`, `GravitationalBootstrapAndInterferometry`, `DeSitterSymplecticCosmology`):
   - Exact 6D RSLD Kerr Carter separation, equatorial photon-ring Lyapunov invariance & spherical radial instability, Kerr superradiance window & inner Cauchy surface-gravity hierarchy (`κ_- > κ_+`), analytic logarithmic Kerr echo-delay spin monotonicity & frequency redshift, Christodoulou displacement + spin memory 6×6 SOS, 4D gravitational S-matrix forward Hankel island & spinning `N₂` CEMZ `3/8` linear envelope, `SO⁺(3,1)` boost-invariant covariant causal-diamond area regulator & interferometric lens overlap bounds, exact 5×5 `so(4,1)` vs `so(3,2)` 45/45 commutator verification & smooth `Λ → 0⁺` contraction, 4D de Sitter 4×4 Majorana & 2×2 `su(2)` spinor impossibility vs. 8×8 (`ℍ²`) Symplectic-Majorana `Cl_{4,1}(ℝ)`, Schwarzschild–de Sitter Nariai ceiling & Bousso–Banks entropy maximum, and massive spin-2 Higuchi unitarity & CEMZ Regge horizon crossover.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero compiler warnings** across all 13 modules.
- **100% clean `#print axioms`** on all 226 theorems.

---

## Directory Structure

```text
contact-ambitwistor-symplectic-gravity/
├── README.md
├── lean-toolchain                                                    # leanprover/lean4:v4.36.0
├── lakefile.toml                                                     # Lake + Mathlib4 v4.36.0 manifest
├── verify.sh                                                         # Automated hygiene & Lake build audit
└── lean/
    ├── ContactAmbitwistorGravity.lean                                # Root barrel importing all 13 modules
    └── ContactAmbitwistorGravity/
        ├── TwistorObstructions.lean                                  # 12 theorems
        ├── BiTwistorMHVObstructions.lean                             # 14 theorems
        ├── AmbitwistorDoublingThickening.lean                        # 16 theorems
        ├── NonCompactSU22KreinObstructions.lean                      # 14 theorems
        ├── GlobalThickeningAndInteriorHorizon.lean                   # 16 theorems
        ├── RealSymplecticLegendrianDiamond.lean                      # 22 theorems
        ├── ContactAmbitwistorReduction.lean                          # 16 theorems
        ├── RealSymplecticGravityDynamics.lean                        # 22 theorems
        ├── CausalHyperbolicitySingularity.lean                       # 18 theorems
        ├── QuantumGravityUVBounds.lean                               # 18 theorems
        ├── KerrSymplecticObservables.lean                            # 18 theorems
        ├── GravitationalBootstrapAndInterferometry.lean              # 17 theorems
        └── DeSitterSymplecticCosmology.lean                          # 23 theorems
```

---

## Module Inventory (`226` Verified Theorems)

| # | Module | Theorems | Core Verified Results |
| :---: | :--- | :---: | :--- |
| 1 | [`TwistorObstructions.lean`](lean/ContactAmbitwistorGravity/TwistorObstructions.lean) | **12** | Universal `SU(n+1)` & `SU(4)` non-polynomial Schur no-go, `L_∞` weight rigidity (`2 - 8b ≤ -6`), quartic Nijenhuis–reality SOS lower bound, 3-patch `sl(4)` BCH Massey norm bound, 6×6 coupled obstruction SOS. |
| 2 | [`BiTwistorMHVObstructions.lean`](lean/ContactAmbitwistorGravity/BiTwistorMHVObstructions.lean) | **14** | Bi-twistor MHV homogeneity & mass-dimension dichotomy, Schouten & 4-pt Hodges–KLT identities, Birkhoff–Grothendieck jumping-line factorization & Frobenius pole bound, Weyl Ostrogradsky disproof, 6×6 Einstein TT kinetic SOS. |
| 3 | [`AmbitwistorDoublingThickening.lean`](lean/ContactAmbitwistorGravity/AmbitwistorDoublingThickening.lean) | **16** | 9-ray null vanishing `o_3(k) = 0 ↔ Φ_{μν} = 0`, Künneth dimensions, `N_{Q_x/ℙ𝔸}` indecomposability & jumping-quadric Čech rank drop, `τ`-real involution & contact 1-form `Θ`, 4-model ambitwistor worldsheet central charges, Shomer–Banks entropy gap. |
| 4 | [`NonCompactSU22KreinObstructions.lean`](lean/ContactAmbitwistorGravity/NonCompactSU22KreinObstructions.lean) | **14** | All-`κ ∈ ℝ` non-compact `SU(2,2)` & `SU(p,q)` Schur no-go, Wallach Casimirs, Krein ghost disproof vs. Mack unitary ladder 6×6 SOS & unbounded higher-spin tower (`-4ℓ`), `ℙℕ` Levi indefiniteness, analytic Petrov Type I CR-breaking lower bound. |
| 5 | [`GlobalThickeningAndInteriorHorizon.lean`](lean/ContactAmbitwistorGravity/GlobalThickeningAndInteriorHorizon.lean) | **16** | Multi-line Čech null-diamond 2×3 & 2×2 SOS and hyperbolic indefiniteness, LeBrun `sl(2)` 3rd-order BCH obstruction, horizon-regular Painlevé–Gullstrand radial identity, `r < 2M` strict infall & inverted centrifugal collapse, Vaidya NEC redshift, Kruskal–Szekeres hyperbola. |
| 6 | [`RealSymplecticLegendrianDiamond.lean`](lean/ContactAmbitwistorGravity/RealSymplecticLegendrianDiamond.lean) | **22** | Resolution of obstructions O1–O5 (bi-chiral Petrov I, degree-≤2 metaplectic Poisson closure, Weinberg `s=2` vs. `s=3`, Bel–Robinson 6×6 SOS, Kontsevich–Segal `+iε` cone, swallowtail Legendrian immersion, Cayley symplectic conservation) and O6 OS Hankel 6×6 SOS & `C³` boundary. |
| 7 | [`ContactAmbitwistorReduction.lean`](lean/ContactAmbitwistorGravity/ContactAmbitwistorReduction.lean) | **16** | Marsden–Weinstein null contact reduction `8 - 3 = 5`, `Sp(4, ℝ)` Sachs screen Wronskian & matter SOS vs. vacuum indefiniteness, `ST*ℝ³ ≅ J¹(S²)` Reeb-chord linking, `r = 3M` closed Reeb orbit, Regge–Wheeler spin barrier `Q_{L,s}(3) = 2(1-s²)`, Groenewold–Van Hove curved Moyal dichotomy. |
| 8 | [`RealSymplecticGravityDynamics.lean`](lean/ContactAmbitwistorGravity/RealSymplecticGravityDynamics.lean) | **22** | Explicit 4×4 real Majorana Clifford `sp(4, ℝ) ≅ so(3, 2)` & Inönü–Wigner contraction, MacDowell–Mansouri–Holst Cayley conservation & `κ → 0` cancellation, Holst Bel–Robinson 6×6 SOS, 3-component OS Hankel 6×6 SOS & 4×4 Stieltjes–Hankel EFT SOS, Christodoulou memory, Verlinde–Zurek Fano factor, Schwarzschild tortoise derivative, and 3 explicit UV open-wall theorems. |
| 9 | [`CausalHyperbolicitySingularity.lean`](lean/ContactAmbitwistorGravity/CausalHyperbolicitySingularity.lean) | **18** | Causally-ordered Goursat `2 × 2` & curved `2 × 3` full-rank SOS & unique forward solve, 5D Legendrian immersion non-degeneracy across caustics, BKL/Kasner Kretschmann identity, golden/silver billiard orbits, Hayward `κ_- > κ_+` mass inflation & NEC/SEC core dichotomy, Raychaudhuri spherical bounce NEC/ANEC obstruction. |
| 10 | [`QuantumGravityUVBounds.lean`](lean/ContactAmbitwistorGravity/QuantumGravityUVBounds.lean) | **18** | Complete 4D ambitwistor anomaly classification, exact Gepner `(k)^r` Diophantine classification & CY₃ moduli bound, Monster `c = 24` polar tachyon & Griess spin-2 obstruction, tensionless `α' = 0` no-go, Schwarzschild `C²/C³`, CEMZ superluminal Shapiro advance bound, Virasoro–Shapiro Level 2/3/4 Legendre positivity, Horowitz–Polchinski entropy match, two rank-6 OS/helicity-spin SOS certificates, `𝒩 = 8` SUGRA & Shomer–Banks frontier. |
| 11 | [`KerrSymplecticObservables.lean`](lean/ContactAmbitwistorGravity/KerrSymplecticObservables.lean) | **18** | Rotating Kerr (`a ≠ 0`) 6D RSLD Carter separation, Petrov Type I discriminant & Type D/I dichotomy, equatorial photon-ring Lyapunov invariance (`R''(r_p) = 6 r_p²`) & spherical radial instability, superradiance window & `Ω_H` spin monotonicity, Cauchy surface-gravity hierarchy (`κ_- > κ_+`), analytic logarithmic Kerr echo-delay spin monotonicity & frequency redshift, Christodoulou displacement + spin memory & QNM 6×6 SOS certificates, and Kerr photon-ring Cayley conservation. |
| 12 | [`GravitationalBootstrapAndInterferometry.lean`](lean/ContactAmbitwistorGravity/GravitationalBootstrapAndInterferometry.lean) | **17** | 4D forward Hankel bootstrap island & outside-island disproof, spinning `N₂` crossing brackets (`h=0, 4`), pure spin-4 `N₂` no-go, sharp `3/4` & `3/8` CEMZ linear envelopes, exact `SO⁺(3,1)` boost-invariant covariant causal-diamond area regulator & lab-cutoff refutation, 3D causal-diamond lens overlap bounds & disconnection null test, Fano-1 scale-cancellation identity, and three 6×6 integer `LDL^T` SOS certificates. |
| 13 | [`DeSitterSymplecticCosmology.lean`](lean/ContactAmbitwistorGravity/DeSitterSymplecticCosmology.lean) | **23** | Exact 5×5 `so(4,1)` vs `so(3,2)` metric preservation, universal 45/45 commutators, translation sign flip & smooth `Λ → 0⁺` Inönü–Wigner contraction; AdS₄ 4×4 Majorana `sp(4,ℝ)` vs dS₄ 4×4 Majorana & 2×2 `su(2)` spinor impossibility and 8×8 (`ℍ²`) Symplectic-Majorana `Cl_{4,1}(ℝ)`; SdS Nariai ceiling (`9 M² Λ ≤ 1`), Bousso–Banks empty-dS entropy maximum & `1/3` deficit, `T_+ > T_c` disequilibrium, tortoise partial-fraction identity; Higuchi unitarity complete `↔` & partially massless decoupling, CEMZ Regge horizon crossover, and three 6×6 integer `LDL^T` SOS certificates. |
| | **Total** | **226** | **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.** |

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
