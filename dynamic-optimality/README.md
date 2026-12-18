# Dynamic Optimality Conjecture — Formal Lean 4 & Exact Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization and **Zero-Dependency Pure-Rust (`-O`)** exact 2D-grid, 1D Mojette–Radon, and skyline-potential verification suite investigating the **Binary Search Tree Dynamic Optimality Conjecture** (Sleator & Tarjan, 1985) through the geometric arborally-satisfied view (Demaine–Harmon–Iacono–Pătrașcu, 2009) and multi-scale 1D Radon projections:

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 26 Lean 4 modules (**350 kernel-verified theorems**).
- **100% clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`, or `[propext]`).
- **Zero external Rust crates** across all 26 exact Pure-Rust (`-O`) verifiers (exhaustive `n = 5, 6, 7, 8` permutation audits, scaling up to `n = 16,384`, constructive elevator/clone/bipartite/hourglass gadgets, exact Dinic max-flow, Betti cycle-excess, triangle/contracted-core & weighted peeling orientability, and evolutionary adversarial stress tests up to `n = 512`).

> **Status:** Active mathematical research archive. **Dynamic Optimality remains open**; every machine-checked theorem, empirical law, counterexample boundary, and remaining structural gap is documented in detail below and in [`docs/PROGRESS_DOSSIER.md`](docs/PROGRESS_DOSSIER.md).

---

## Directory Structure

```text
dynamic-optimality/
├── README.md
├── lean-toolchain                                      # leanprover/lean4:v4.36.0
├── lakefile.toml                                       # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                           # Automated Lean hygiene, Lake & Pure-Rust verifier
├── lean/
│   ├── DynamicOptimality.lean                          # Root barrel module importing all 26 formal suites
│   └── DynamicOptimality/
│       ├── MojetteRadonLowerBounds.lean                # 1D Mojette-Radon mass conservation, toll duality & IRB bridge (13 theorems)
│       ├── SeamFreeThreeGridPeeling.lean               # Three-Grid seam-free windows, multi-front peeling & 4-angle Parseval (12 theorems)
│       ├── ThreeTypeGreedyDecomposition.lean           # 3-type Greedy split (T1/T2A/T2B), Z-switch column law & Staircase Trap (13 theorems)
│       ├── UniversalBuryingAndGlobalCharging.lean      # Unconditional Type-1 burying (T1<=n-1), Piece-2 funnel & 5*OPT bridge (11 theorems)
│       ├── PrepaidBuryingAndWilber2Tightness.lean      # Prepaid-token single-use burying & Wilber-2 funnel tightness (14 theorems)
│       ├── SkylinePotentialTelescope.lean              # Row-by-row 1D skyline potential reductions & negative-surplus 4*OPT (10 theorems)
│       ├── SynthesizedSkylineCartesianPotential.lean   # Quarter-integer Phi_clean = DH + (1/4)DirSw + (1/4)CartLog & cw=2 bridge (12 theorems)
│       ├── OuterEnvelopeCockedPotential.lean           # Outer-envelope EnvCocked potential (+1 lock on 8! & BitRev_1024) & valley wall (13 theorems)
│       ├── SymmetricValleyEnvelopePotential.lean       # Symmetric valley-height potential 2*EnvCocked + DistinctValEnvY & cw=4 bridge (14 theorems)
│       ├── UnifiedValleyPotential.lean                 # Unified Phi_Unified = EnvCocked + DistinctValEnvY for T2A + T2B & 14*OPT bridge (14 theorems)
│       ├── MonotonicityAndSurvivingTwins.lean          # Unconditional all-n monotonicity laws, half-weight refutation & surviving-twin bridge (14 theorems)
│       ├── MultiplicityCappedValley.lean               # Multiplicity-capped Phi_K = EnvCocked + DVYCapK, Wilber-2 epochs & 13*OPT bridge (14 theorems)
│       ├── DualChannelRadonWilber2.lean                # Dual-channel Three-Grid Radon (W3) + Wilber-2 (W2) + Phi1/Phi2 & 10-16*OPT bridges (14 theorems)
│       ├── RadonCutInjection.lean                      # 1-to-1 Three-Grid Radon-cut injection, arboral pre-flipper exclusion & scale dichotomy (14 theorems)
│       ├── NestedScaleDecomposition.lean               # Type-2B opposite-side source law, x_t anti-shielding, pure-W3 & half-W2 bounds (14 theorems)
│       ├── DirectionalRadonDescent.lean                # Directional w3 = w3_R2L + w3_L2R partition, finite descent & flip conservation (14 theorems)
│       ├── DualChannelNecessityAndShielding.lean       # Constructive OneScaleT2B refutation of pure-W3, RightEnv sandwich & Scale+Shield (14 theorems)
│       ├── ScaleShieldInterleaving.lean                # Unconditional Type-2B R-L-R interleaving, InwardSteppingStone & Scale+Shield (14 theorems)
│       ├── StrictDyadicMatchingAndEpochs.lean          # Unconditional matched_Ik <= 3*w3 LCA collision bound & strict I_k / epochs (14 theorems)
│       ├── ElevatorCloneObstructionAndUnifiedCredit.lean # Unified Phi2 credit, Phi_same & 3-tier height-cap clone obstruction (14 theorems)
│       ├── CreationRowChargingAndT2ACloneObstruction.lean # Creation-row T2B transitions, T2A_V5 obstruction & 11*OPT reduction (14 theorems)
│       ├── TwoEndpointFlowOrientability.lean           # Two-endpoint max-flow orientability (G_BB, G_2A), B2B_DE_v8 & 11*OPT flow theorem (14 theorems)
│       ├── WeightedPeelingAndGraphSimplicity.lean      # Unconditional G_BB simplicity, weighted peeling orientations & 13*OPT reduction (14 theorems)
│       ├── Wilber2MultiplicityAndCycleExcess.lean      # Unconditional t2B>=2=>w2>=2, w2=1 contraction, Betti cycle-excess & 11*OPT (14 theorems)
│       ├── ParallelDiamondAndCoreDecomposition.lean    # Parallel diamond forcing, 2-degenerate closure & hybrid 3-core 13*OPT (14 theorems)
│       └── TriangleOrderingAndContractedCoreDensity.lean # Universal triangle w2>=2, unicyclic upgrade & contracted 2-core 13*OPT (14 theorems)
├── verification/
│   ├── Cargo.toml                                      # Zero-dependency Rust crate (`dynamic_optimality_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/                                        # 26 Pure-Rust (-O) exact 2D-grid, Radon & triangle/core verifiers
│   └── results/                                        # Reproducible sanitized JSON audit logs (26 files)
└── docs/
    └── PROGRESS_DOSSIER.md                             # Complete mathematical dossier, verified laws & honest open boundaries
```

---

## Formal Lean 4 Modules (350 Kernel-Verified Theorems, `0 sorry`)

| Module (`DynamicOptimality.*`) | Verified Theorems | Key Machine-Checked Results |
| :--- | :---: | :--- |
| `MojetteRadonLowerBounds` | **13** | 1D Mojette–Radon mass conservation across 4 angles; multi-angle backprojection toll duality; 2D transpose symmetry (`OPT(P) = OPT(Pᵀ)`); exact `2n + |IRB| ≤ 2·OPT`; 4-angle union dominance; exact `Identity` anti-diagonal zero-gap optimality (`OPT = 2n - 1`); universal reduction from 4-angle 1D Radon IRB to Dynamic Optimality; two `6×6` integer SOS positivity certificates. |
| `SeamFreeThreeGridPeeling` | **12** | Three-Grid seam-free corridor width bound; multi-front peeling monotonicity chain; 4-angle Mojette–Parseval coercivity (`3‖f‖² ≤ Vert² + Horiz² + Diag² + AntiDiag²`); corridor interloper peeling bound; `99%`-capture competitive-ratio preservation; local charging & trap-ceiling `≤ 2` bridges; `Finset.range` 3-shift window sum; two `6×6` SOS certificates. |
| `ThreeTypeGreedyDecomposition` | **13** | Exact 3-type decomposition of Greedy BST extra dots (`Direct-X`, `Opposite-Side Z-Switch`, `Same-Side Funnel Squeeze`); column Z-switch dominance by 1D vertical alternations; Three-Grid Wilber soundness (`W₁₀ + W₁₁ + W₁₂ ≤ 6·OPT`); Staircase Trap refutation of vertical-only local window charging paired with exact diagonal-funnel optimality (`3n - 3 ≤ 2·OPT`); `Greedy` own-IRB self-certification; two `6×6` SOS certificates. |
| `UniversalBuryingAndGlobalCharging` | **11** | Inductive proof of unconditional **Piece #1 Type-1 burying** (`B(n) ≤ n`); Piece #2 funnel-squeeze reduction (`T2B ≤ (n + W₂)/2 ⟹ T2B ≤ OPT`); Piece #3 global Three-Grid Z-switch reduction (`T2A ≤ W₃/3 ⟹ T2A ≤ 2·OPT`); **Master Three-Piece `5·OPT` Assembly Theorem**; global `Extra ≤ (2/3)W₃ ⟹ Greedy ≤ 5·OPT`; adversarial `T2B` slack margin (`5·Greedy ≤ 26·OPT`); two `6×6` SOS certificates. |
| `PrepaidBuryingAndWilber2Tightness` | **14** | Single-use prepaid-token burying induction (`reuse ≤ 1`); internal/injected Z-switch splitting; sharp **Wilber-2 funnel tightness theorem** (`T1 ≤ n - 1, T2A ≤ n + W₂, T2B ≤ (n + W₂)/2 ⟹ 2·Greedy ≤ 7n + 3·W₂ - 2 ≤ 10·OPT`); parameterized `(2 + 2C + 2D)·OPT` master reduction; dual-channel Three-Grid + Funnel combination; honest counterexample refutation of universal injection distance-shrinkage; two `6×6` SOS certificates. |
| `SkylinePotentialTelescope` | **10** | Bounded 1D skyline potential surplus reduction (`T2A ≤ W₂ + c·n ⟹ Greedy ≤ (4 + c)·OPT`); negative-surplus **`Greedy ≤ 4·OPT`** theorem; adversarial surplus margin **`Greedy ≤ 4.82·OPT`**; exact `StaircaseDrop` discharge (`+62 → +2`) and `DirSw` final-row cancellation; honest refutation of zero-potential row-by-row bounds; two `6×6` SOS certificates. |
| `SynthesizedSkylineCartesianPotential` | **12** | Zero-boundary non-negativity for superlinear potentials (`Φ(0) = 0, Φ(n) ≥ 0 ⟹` zero boundary penalty even for `Θ(n log n)` Cartesian-tree log potentials); quarter-integer scaling `4·Φ_clean = 4·DH + DirSw + CartLog`; `c_w = 2` funnel-weighted Dynamic Optimality bridge (`Greedy ≤ (5 + c)·OPT`); `StaircaseDrop` constant `+2` discharge; isolated log-spike linearity; two `6×6` SOS certificates. |
| `OuterEnvelopeCockedPotential` | **13** | Outer-envelope cocked potential `EnvCocked(t)` bounds (`≤ 2n`); exact `+1` amortized step reduction (`T2A ≤ 2·W₂ + n ⟹ Greedy ≤ 6·OPT`); exact outer-envelope flip cancellation (`k + (1 - k) = 1`) certifying `StairDrop_512` (`+510 → +1`), `Nested_512` (`+127 → +1`), and `BitReversal_1024` (`+9 → +1`); disjoint cocked directions; `8! = 40,320` exhaustive certificate; outer-plus-interior valley decomposition; two `6×6` SOS certificates. |
| `SymmetricValleyEnvelopePotential` | **14** | Symmetric valley-height envelope potential `Φ_Val(t) = 2·EnvCocked(t) + DistinctValEnvY(t)` combining outer skylines with distinct local-valley staircase heights; left/right mirror invariance; shelf-deposit ceiling (`ΔDistinctValEnvY ≤ 2`); half-integer telescoping (`2·t2a - 8·w2 + ΔΦ_Val ≤ 3 ⟹ T2A ≤ 4·W₂ + (3/2)n`); **`Greedy ≤ 13·OPT`** three-piece reduction; `n = 15` valley resolution & `n = 128` `cw = 4` separation over outer-only `EnvCocked`; `ValTorture_k64` collapse; two `6×6` SOS certificates. |
| `UnifiedValleyPotential` | **14** | Three-channel Piece #3 mechanism (`t2a = out + kill + surv`, `surv ≤ 4·w₂ ⟹ 2·t2a - 8·w₂ + 2·ΔEnv + ΔDVY ≤ 3`); Piece #2 same-side funnel-squeeze bound (`2·t2b - 6·w₂ + ΔDistinctValEnvY ≤ 1 ⟹ T2B ≤ 3·W₂ + (1/2)n`); **single pure-integer unified potential** `Φ_Unified(t) = EnvCocked(t) + DistinctValEnvY(t)` bounding **`t2a + t2b`** simultaneously; **`Greedy ≤ 14·OPT`** (`cw = 5`), **`16·OPT`** (`cw = 6`), and **`18·OPT`** (split assembly) reductions; two `6×6` SOS certificates. |
| `MonotonicityAndSurvivingTwins` | **14** | **Unconditional all-`n` height-monotonicity theorems** proving `out_h + ΔEnvCocked ≤ 2` and `kill_h + ΔDistinctValEnvY ≤ 2` for every access sequence of arbitrary length; honest refutation of half-weight `0.5·DistinctValEnvY` on `InterTwin(k = 80)` (`+22.5 > +1.5`, scaling linearly to `+102.5` at `k = 320`) and pure `DistinctValEnvY` without `EnvCocked` on outer-edge twins (`+14 > +2`); **Master Surviving-Twin All-`n` Reduction** collapsing Piece #3 solely to `surv_h ≤ 3·w₂` (`2·Greedy ≤ 37·OPT`, `Greedy ≤ 19·OPT`); two `6×6` SOS certificates. |
| `MultiplicityCappedValley` | **14** | **Unconditional all-`n` monotonicity for the multiplicity-capped family** `Φ_K = EnvCocked + DVYCapK` (`kill_k + ΔDVYCapK ≤ 2K`, `t2a + ΔΦ_K ≤ surv_k + 2K + 2`); honest Wilber-2 epoch-microscope refutations on `Crowded_n96_C` (`7` twins in 1 epoch: `surv = 8 > 3·2`, `Uni5 = +3 > +2`); sharp **`Φ₂` (`cw = 4 ⟹ Greedy ≤ 13·OPT`, `cw = 5 ⟹ 15·OPT`)** and **`Φ₃` (`15·OPT`)** reductions; general `(2 + c_n + 2c_w)·OPT` bridge; Wilber-2 Epoch-0 ceiling (`ep0 ≤ 1`); two `6×6` SOS certificates. |
| `DualChannelRadonWilber2` | **14** | **Dual-channel charging combining seam-free Three-Grid 1D Radon (`W₃ ≤ 6·OPT`), Wilber-2 (`W₂ ≤ 2·OPT`), and valley potentials (`Φ₁`, `Φ₂`)**: optimal **`10·OPT` ridge** (`0.5·W₃ + W₂ + Φ₂ ≤ 3`), pure-integer **`12·OPT`/`13·OPT`** bounds (`W₃ + W₂ + Φ₂ ≤ 2/3` and `W₃ + 2·W₂ + Φ₂ ≤ 1`), **`14·OPT`** (`W₃ + 2·W₂ + Φ₁ ≤ 2`), **zero-slack `16·OPT`** (`2·W₃ + W₂ + Φ₂ ≤ 0`), general `(2 + c_n + 6c₃ + 2c₂)·OPT` master theorem, refutations of single-grid `W₁` Haar seams (`+6`) and zero-potential `W₃` (`+1,000`), and two `6×6` SOS certificates. |
| `RadonCutInjection` | **14** | **1-to-1 Three-Grid Radon-cut injection & scale dichotomy bridge**: arboral empty-rectangle pre-flipper exclusion (`x < m, m ≤ z, ¬(x < z < x_t), z ≠ x_t ⟹ x_t < z`), scale dichotomy (`n_scales = matched + unmatched ≤ w₃ + w₂`), exact assembly with unconditional `Φ₂` monotonicity (`out_h + ΔEnv ≤ 2`, `kill₂ + ΔDVYCap2 ≤ 4`) yielding **`Greedy ≤ 16·OPT`** (and `22·OPT` under double-Radon), bounded per-scale multiplicity reduction `(8 + 8M)·OPT`, zero-slack `(2, 1)` telescoping, corridor separation guarantees, and two `6×6` SOS certificates. |
| `NestedScaleDecomposition` | **14** | **Nested multi-hit scale decomposition, Type-2B source law & pure-`W₃` reductions**: unconditional Type-2B opposite-side source laws (via exact interval exclusion `(px - x)(px - x_t) > 0`: left hit `x < x_t ⟹ x_t < perm[y]`, right hit `x > x_t ⟹ perm[y] < x_t`), unconditional `x_t`-emptiness anti-shielding (`max_le < y ≤ ly_u ⟹ max_le < ly_u`, forcing any blocker strictly right of `x_t`), **pure Three-Grid `W₃` + `Φ₂` reductions with zero Wilber-2** (`surv₂ ≤ w₃ ∧ t₂B ≤ w₃ ⟹ Greedy ≤ 20·OPT`, tightening to `17·OPT` under row slack `+3`), **half-`W₂` tightening** (`2(surv₂ + t₂B) ≤ 2w₃ + w₂ ⟹ Greedy ≤ 15·OPT`), channel-separation refutations (`t₂B > w₂`, `esc > w₃`, `esc > cuts_span + w₂`), and two `6×6` SOS certificates. |
| `DirectionalRadonDescent` | **14** | **Directional Three-Grid Radon-cut descent & flip conservation**: exact directional partition `w₃ = w₃_R2L + w₃_L2R`; **finite-descent pre-flipper dichotomy** (Case-2b pre-flipper `z ∈ (x_t, m)` strictly shrinks distance `0 < z - x_t < p - x_t` and terminates at finest width-2 cut `x_t + 1 ≤ z`; Case-2a pre-flipper `z < x < x_t` creates a left-to-right gap `2 ≤ x_t - z`, transferring stolen flips to the opposite crossing direction); two-sided flip conservation & opposite-side scale matching (`unm_opp ≤ w₂`); directional `Φ₂` master reduction (`Greedy ≤ 20·OPT`); refutations of single-grid `w₁` (`b - w₁ = +5`), one-directional bounds without conservation (`rb - L2R = +2`), and strict source monotonicity; two `6×6` SOS certificates. |
| `DualChannelNecessityAndShielding` | **14** | **Strict two-way necessity of `W₃ + W₂`, constructive one-scale refutation of pure-`W₃`, & `RightEnv` sandwich**: honest linear refutation of pure-`W₃` (`OneScaleT2B_out_k64`: `t₂B = 63, w₃ = 11`, `b - w₃ = +52`) and naive finite-descent collision bounds (`c_src = 32, c_hit = 50`); exact Wilber-2 capture of `OneScaleT2B_out(k)` (`w₂ = 2k - 1 ≥ k - 1 = t₂B`) & zero-slack dual closure (`(1, 2) ≤ 0, (2, 1) ≤ 0`); strict two-way necessity witness (`W₂` fails to `+4`, `W₃` fails to `+52`, `W₃ + W₂` dominates both); unconditional `RightEnv` equal-or-taller opposite-side wall & sandwich theorems for `exact_surv₂`; **Scale-Plus-Shield decomposition** (`esc_scale + esc_shield ≤ w₃ + w₂ ⟹ Greedy ≤ 16·OPT`); two `6×6` SOS certificates. |
| `ScaleShieldInterleaving` | **14** | **Unconditional Type-2B right-left-right interleaving & orthogonal Scale-Plus-Shield reductions**: column `x_j` blocks every access `> x_j` from lifting `x_{j+1}` above `y_j`, forcing an interleaved access `perm[r*] ≤ x_j < x_t` strictly in `(y_j, y_{j+1})` (`2(m - 1)` strict crossings for `m` left Type-2B hits); constructive `InwardSteppingStone_k64` anti-dodge collapse (`t₂B → 1, w₂ = 128`); honest unsided `esc_shield` `+1` separation at `n = 128`; orthogonal Scale-Plus-Shield reductions (`Greedy ≤ 17·OPT` at `+1` slack, parameterized `(8 + 6c_sc + 2c_sh)·OPT`, and zero-slack `12·OPT` / `16·OPT`); two `6×6` SOS certificates. |
| `StrictDyadicMatchingAndEpochs` | **14** | **Unconditional Three-Grid LCA collision bound (`matched_Ik ≤ 3·w₃`) & strict `I_k` / epoch separation**: single-side exclusivity (`0` left/right collisions on any dyadic node) + Three-Grid `1/6`-padding (`W ≤ 6d < 8d`) trapping at most 3 dyadic scales per flipping node (`unconditional_matched_ik_le_3w3` for all `n → ∞`); strict single-node Half-A assembly (`sc_sided ≤ 3·w₃ + 2·w₂`, zero `±2` fudge window); combined Half-A + Half-B + `Φ₂` monotonicity reductions (`Greedy ≤ 32·OPT`, `26·OPT` under empirical `ikColl ≤ 2`); honest refutations of `strict_unm ≤ w₂` (`+2`) and single-epoch uniqueness (`1sc1ep = 3 > 1`); two `6×6` SOS certificates. |
| `ElevatorCloneObstructionAndUnifiedCredit` | **14** | **Unified `Φ₂` credit accounting, `Φ_same` descendant-link potential, & 3-tier Height-Cap Clone Obstruction Hierarchy**: unconditional unified `Φ₂` monotonicity across ALL `(t₂A + t₂B)` hits (`out_all + ΔEnv ≤ 2`, `kill₂_all + ΔDVYCap2 ≤ 4`); unconditional monotonicity of `Φ_same` (`ΔΦ_same ≤ 2`); Tier-1 `InwElev_m1_k64` refuting uncredited `t₂B` escape (`+56`) while unified `Φ₂` absorbs it (`ΔΦ₂ = -60`); Tier-2 `InwElev_m3/m4` linearly refuting `Φ₂` and uncapped `DVY` for EVERY constant `C`, while `Φ_same` absorbs both `InwElev_m4` and `AccVal_m4` (`ΔΦ_same = -(k - 2)`); Tier-3 `SameDirVal_m3/m4` linearly refuting `Φ₂ + Φ_same` for EVERY constant `C`, establishing the **General Height-Cap Clone Obstruction Theorem** for all caps `K ≥ 1`; global amortized budget preservation (`4484 ≤ (11362 + 2823)/3`, ratio `0.3161`); Global Creation-Row Charging Master Reduction; two `6×6` SOS certificates. |
| `CreationRowChargingAndT2ACloneObstruction` | **14** | **Creation-row type-transition decomposition (`T₂B = B₁ + B_A + B_B`), `T₂A`-only clone-elevator obstruction (`T2A_V5`), & zero-potential `11·OPT` reduction**: unconditional `B₁ ≤ T₁ ≤ n - 1` and `B_A ≤ T₂A`; unconditional Disjoint Consumer-Interval Law (`x₁ < q₁ < x₂ < q₂ < ... < p`) and Wilber-2 activation span (`t₂B ≥ 1 ⟹ w₂ ≥ 1`); honest universal refutation of `Φ₂` on **`T₂A` ALONE** (`T2A_V5_inw_m4_k64`: `t₂A = 65, s₂A = 64, t₂B = 0, w₃ = 5, w₂ = 2, ΔΦ₂ = +3`, gap `+61`); creation-row Radon prepayment (`crW3 = 552` on `T2A_V5_m4_k64`, `crW3 = 405` on `SameDir_m4_k64`, global `5·T₂A ≤ W₃` on both); sharp `B_B ≤ W₂` tightness (`132 ≤ 134`); **`11·OPT` zero-potential Global Creation-Chain Master Reduction** (`B_B ≤ W₂ ∧ 2·T₂A ≤ W₃ ⟹ Greedy ≤ 11·OPT`); two `6×6` SOS certificates. |
| `TwoEndpointFlowOrientability` | **14** | **Two-endpoint max-flow orientability of `G_BB` (`cap = w₂`) and `G_2A` (`cap = w₃/2`)**: honest universal refutation of per-step `b2b_L(t) ≤ C·(w₃ + w₂)` via double-elevator `B2B_DE_v8(k)` (`b2b_L = 64, w₃ = 5, w₂ = 2`, gap `+57`); refutation of consecutive `B_from_B` outward monotonicity (`r₁ = 45 > 44 = r₂`); two-endpoint orientability & Hakimi induced subgraph density laws (`|E_BB(S)| ≤ W₂(S)` and `2·|E_2A(S)| ≤ W₃(S)`); exact zero-deficit flow audits on 32-clone `T2A_V5_m32_k32` (`n = 2,436`), multi-zone `K_kr_k32_r32` (`n = 2,420`), `B2B_DE_v8_k64`, and `BitRev_16384` (`T₂A / W₃ = 0.3687 < 3/8`); **Zero-Potential Two-Endpoint Flow `11·OPT` & `(12c_a + 2c_b + 3)·OPT` Master Theorems**; two `6×6` SOS certificates. |
| `WeightedPeelingAndGraphSimplicity` | **14** | **Unconditional `G_BB` graph simplicity (`max_mult = 1`), weighted peeling orientations, & constructive obstructions**: unconditional Opposite-Side Access Ordering (`p(t) < p(y)` for left-scan `T₂B`, `p(y) < p(t)` for right-scan `T₂B`) excluding opposite-side parallel edges for all `n → ∞`; unconditional `|V_active(G_BB)| ≤ W₂(P)`; weighted peeling orientation bounds & Handshaking density bridge; constructive linear refutation of `Span-Shorter` on `G_2A` via `T2A_V5_FarLeftP(k, m = 4)` (`load = k + 2, w₃ = 5`, ratio `13.20` at `k = 64`); explicit `n = 64` `K_4` 3-core & directed `K_{2,2}` refutation of `degeneracy(G_BB_L) ≤ 2` (`|V| = 4, |E| = 6, K_{2,2} = 2`, yet `∑ w₂ = 18 = 3·|E|`); linear refutation of pure source/consumer charging and time-extremal peeling (`t_ext`) via `B2B_DE_v8_out(k)` (`out = 63, in = 64, w₂ = 2`) and `B2B_TrueHourglass(k)` (`(k - 1)/2 = 15.50` at `k = 32`); **Zero-Potential `13·OPT` Weighted Peeling Master Theorem** (`BB_peel ≤ 1 ∧ 2A_peel ≤ 2/3 ⟹ Greedy ≤ 13·OPT`); two `6×6` SOS certificates. |
| `Wilber2MultiplicityAndCycleExcess` | **14** | **Unconditional Wilber-2 Multiplicity Law (`t₂B ≥ 2 ⟹ w₂ ≥ 2`), `w₂ = 1` degree-2 contraction, & Euler Betti-number cycle-excess density**: unconditional Three-Grid consecutive-step base floor (`w₃(t) ≥ 3` for all `t ≥ 1`, immediately peeling all degree `≤ 2` vertices of `G_2A` at ratio `≤ 2/3`); **unconditional `t₂B(t) ≥ 2 ⟹ w₂(t) ≥ 2` for all `n → ∞`** (two-sided empty-rectangle exclusion + same-side leftmost-blocker descent `b* = min(S_blk)`); unconditional `w₂(v) = 1 ⟹ in_deg ≤ 1 ∧ out_deg ≤ 1 ∧ deg ≤ 2` with exact deficit invariance under leaf deletion and degree-2 contraction (eliminating all `w₂ = 1` vertices from `|E_BB(S)| ≤ W₂(S)`); **Euler Betti-number cycle-excess identity** `W₂(H) - |E_BB(H)| = c(H) + ∑(w₂ - 1) - β₁(H)` unconditionally closing **all forests (`β₁ = 0`) and all unicyclic components (`β₁ = 1`)** of `G_BB`; **Betti-Excess + Radon `11·OPT` Master Theorem**; two `6×6` SOS certificates. |
| `ParallelDiamondAndCoreDecomposition` | **14** | **Unconditional Parallel Diamond Forcing Law on `G_BB_L`, 2-Degenerate Closure of `G_2A`, & Hybrid 3-Core Peeling Reduction**: proves at most one intermediate vertex `c_i` across `k` parallel left-scan paths `z → c_i → t*` can reuse a single `T₂B` column (`w₂ = 1`), forcing `k - 1` intermediates to have `w₂(c_i) ≥ 2` and yielding `|E(H)| + 3 ≤ W₂(H)` and `β₁(H) + 2 ≤ excess(H)` unconditionally for all `k ≥ 1`; proves **unconditional `13·OPT` closure** whenever `G_BB` is a forest and `G_2A` is 2-degenerate (closing `T2A_V5_m4`, `T2A_V5_m32`, `T2A_V5_FarLeftP`, and `K_kr(64, 32)` automatically); **Hybrid 2-Shell + 3-Core Peeling `13·OPT` Master Reduction** (`3-core(G_2A)` weighted peeling `≤ 1/2` + `w₃ ≥ 3` on the 2-shell); exact 3-core witnesses (`BitRev_2048`, `SameDir_m4_k64`, `B2B_DE_v8_k64` all with `miss9 = 0, coll9 = 1`); honest refutation of 2-core one-sided degree bounds (`out/w₂ = 2.0, in/w₂ = 1.5`) while `β₁ - excess ≤ -2`; two `6×6` SOS certificates. |
| `TriangleOrderingAndContractedCoreDensity` | **14** | **Unconditional No-Mixed-2-1-Triangle Law, Universal Triangle `w₂ ≥ 2` Theorem, Unicyclic Upgrade, & Contracted 2-Core Floor**: proves no triangle in `G_BB` can have two left-scan edges and one right-scan chord (or vice versa) by access-ordering transitivity; proves **every single vertex of every triangle `C_3` in `G_BB` satisfies `w₂(v) ≥ 2`** (`excess ≥ 3`, `β₁ + 2 ≤ excess`, `|E| + 3 ≤ W₂`); upgrades every cycle `C` (`|V| ≥ 3`) via distinct source+sink (`v_min, v_max`) to `|E(C)| + 2 ≤ W₂(C)`; establishes the **Contracted 2-Core `2·|V(H')| ≤ W₂(H')` Floor** (automatically closing `K_4 - e`, `K_4`, `K_5`, and every contracted 2-core with `|E(H')| ≤ 2·|V(H')|`); honestly refutes subsequence-only `2·|E(H₃)| ≤ W₃(P|_{H₃})` while `2·|E(H₃)| ≤ fullW₃` holds; **Contracted-Core Average-Degree-4 + 3-Core `13·OPT` Master Theorem**; two `6×6` SOS certificates. |

---

## Key Mathematical Laws & Structural Reductions

1. **Three-Piece Greedy BST Decomposition and `5 · OPT` Master Assembly:**

$$
\operatorname{Greedy}(P) = n + T_1(P) + T_{2A}(P) + T_{2B}(P), \qquad T_1(P) \le n - 1 \quad (\text{unconditional burying law})
$$

$$
T_{2A}(P) \le W_2(P) + n \;\wedge\; T_{2B}(P) \le \frac{n + W_2(P)}{2} \;\Longrightarrow\; 2\operatorname{Greedy}(P) \le 7n + 3W_2(P) - 2 \le 10\operatorname{OPT}(P)
$$

2. **Outer-Envelope Cocked Z-Switch Potential (`EnvCocked`):**

$$
\Phi_{\mathrm{env}}(t) = \big|\{x \in \mathrm{LeftEnv}(y_G) : \mathrm{dir}[x] = +1\}\big| + \big|\{x \in \mathrm{RightEnv}(y_G) : \mathrm{dir}[x] = -1\}\big|
$$

$$
t_{2A}(t) + \Delta \Phi_{\mathrm{env}}(t) \le 2 w_2(t) + 1 \;\; (\forall t) \;\Longrightarrow\; T_{2A}(P) \le 2 W_2(P) + n \;\Longrightarrow\; \operatorname{Greedy}(P) \le 6\operatorname{OPT}(P)
$$

3. **Symmetric Valley-Height Envelope Potential (`Φ_Val = 2·EnvCocked + DistinctValEnvY`):**

$$
\Phi_{\mathrm{Val}}(t) = 2\,\Phi_{\mathrm{env}}(t) + \big|\{y_G[x] : x \in \mathrm{ValleyEnv}_{-1}\}\big| + \big|\{y_G[x] : x \in \mathrm{ValleyEnv}_{+1}\}\big|
$$

$$
2\,t_{2A}(t) - 8\,w_2(t) + \Delta \Phi_{\mathrm{Val}}(t) \le 3 \;\; (\forall t) \;\Longrightarrow\; 2\,T_{2A}(P) \le 8\,W_2(P) + 3n \;\Longrightarrow\; \operatorname{Greedy}(P) \le 13\operatorname{OPT}(P)
$$

4. **Unified All-in-One Valley-Envelope Potential (`Φ_Unified = EnvCocked + DistinctValEnvY` for `T₂A + T₂B`):**

$$
\Phi_{\mathrm{Unified}}(t) = \mathrm{EnvCocked}(t) + \mathrm{DistinctValEnvY}(t)
$$

$$
(t_{2A}(t) + t_{2B}(t)) - 5\,w_2(t) + \Delta \Phi_{\mathrm{Unified}}(t) \le 2 \;\; (\forall t) \;\Longrightarrow\; T_{2A}(P) + T_{2B}(P) \le 5\,W_2(P) + 2n \;\Longrightarrow\; \operatorname{Greedy}(P) \le 14\operatorname{OPT}(P)
$$

5. **Dual-Channel Seam-Free Three-Grid 1D Radon (`W₃`) + Wilber-2 (`W₂`) + Valley Potential (`Φ₂`):**

$$
(t_{2A}(t) + t_{2B}(t)) - w_3(t) - 2\,w_2(t) + \Delta \Phi_2(t) \le 1 \;\; (\forall t) \;\Longrightarrow\; \operatorname{Greedy}(P) \le 13\operatorname{OPT}(P)
$$

$$
(t_{2A}(t) + t_{2B}(t)) - 2\,w_3(t) - w_2(t) + \Delta \Phi_2(t) \le 0 \;\; (\forall t) \;\Longrightarrow\; \operatorname{Greedy}(P) \le 16\operatorname{OPT}(P)
$$

---

## Exact Numerical Verification Highlights (Pure Rust `-O`, Zero External Crates)

- **Seam-Free Three-Grid 4-Angle Radon + Multi-Front Peeling (`n = 6 .. 256`):**
  - Exhaustive soundness on all `720` permutations of `n = 6`: `0 / 720` violations of `OPT ≥ n + |IRB|/2`; 4-angle dyadic Radon strictly beats vertical-only on `687 / 720` (`95.4%`).
  - Eliminating rigid Haar seams via 3-shift overlapping corridors + 3-pass multi-front peeling lifts capture of full 2D `IRB` from `91.6%` to **`100.00%`** on `31 / 35` rows up to `n = 256` (including `BitReversal(256): 2099 / 2099`, `Random99(64): 273 / 273`, `Random99(128): 687 / 687`, and `100.0%` on all evolved adversarial traps; `99.65%–99.70%` on the remaining 4 random rows).
- **Exact 3-Type Decomposition & Global Charging (`n = 7` exhaustive + `n = 16 .. 512` + `10,000+` adversarial mutations):**
  - **`T1 ≤ n - 1`:** `0 / 5,040` violations across all `7!` permutations (proved unconditionally via permanent column burying).
  - **`T2A(x) ≤ ColAlt(x)`:** `0 / 5,040` violations across all `7!` permutations; `100.0%` of Greedy's own empty rectangles are pairwise arborally independent (`GrdOwnIRB == Extra` across all `28 / 28` sequences up to `n = 128`).
  - **Global Wilber-2 & Three-Grid Ceilings:** Across all `5,040` `n = 7` permutations, scaling to `n = 512`, and `5,500+` adversarial mutations: `T2A - W₂ ≤ n` (`0 / 5,040` violations; negative `-165` on `Random99(512)`; `+7 = log₂(512) - 2` on `BitReversal(512)`; max adversarial `+0.8125n < n`), `T2A / W₃ ≤ 0.334 ≈ 1/3`, and `T2B / (n + W₂) ≤ 0.5065`.
- **Outer-Envelope Cocked Potential (`EnvCocked`) Kill-Test (`n = 8` exhaustive + `n = 16 .. 1024` + `12,500` random & `13,000` adversarial mutations):**
  - Exact `t₂A(t) - 2w₂(t) + ΔEnvCocked(t) ≤ 1` holds with **`0 / 40,320` violations across all `8!` permutations**, **`MAX = +1` across `5,000` adversarial `n = 16` mutations**, and **`+1.00` exact collapse** on unseen `StairDrop_512` (`RAW = +510`), `Nested_512` (`RAW = +127`), and `BitReversal_64..1024` (`RAW = +9`).
  - **Exact Honest Open Boundary Caught by Kill-Test:** On `10,000` random `n = 32` permutations, `99.86%` (`9,986 / 10,000`) obey `≤ +1`; the `0.14%` (`14 / 10,000`, up to `+8` under `5,000` adversarial mutations) arise strictly from **interior-valley wall shadowing** (cocked interior staircases hidden behind two taller outer boundary walls).
- **Symmetric Valley-Height Envelope Potential (`Φ_Val = 2·EnvCocked + DistinctValEnvY`) Stress-Test (`n = 8` exhaustive + `n = 15 .. 2,048` + `12,860` random & `34,800+` adversarial mutations):**
  - Resolves the `n = 15` interior-valley counterexample (`+2.0 → +1.5`) while capping wide horizontal shelf deposits at `ΔDistinctValEnvY ≤ +2` (`+1.0` unscaled).
  - At `cw = 3`: **`0 / 12,860` violations** across all random sweeps (`n = 32, 64, 128, 256, 512`), whereas outer-only `EnvCocked` breaks to `+3.0` at `n = 128..512` (adversarial multi-start search finds crafted `cw = 3` witnesses at `n = 32` (`+2.0`) and `n = 64` (`+3.5`)).
  - At **`cw = 4`** (`2·t₂A - 8·w₂ + ΔΦ_Val ≤ 3`, i.e., `≤ +1.5`): **`0` violations across every test run**—all `40,320` permutations of `n = 8`, `BitRev_2048` (`+1.0`), `Stair_1024` (`+1.5`), `Nested_1024` (`+1.0`), 64-step hidden-valley torture (`ValTorture_k64`, `+1.5`), all `12,860` random permutations up to `n = 512`, `34,800` direct `cw = 4` evolutionary mutations (`n = 32, 64, 128`), and `Env`-guided attacks reaching raw spikes `t₂A - 4w₂ = +34` (including the `n = 128` witness where outer-only `EnvCocked` violates `cw = 4` at `+2.0`).
- **Unified Valley-Envelope Potential (`Φ_Unified = EnvCocked + DistinctValEnvY`) & Piece #2 (`T₂B`) Stress-Test (`n = 8` exhaustive + `n = 15 .. 2,048` + `12,700` random & 15 multi-start adversarial attacks):**
  - **Piece #3 Three-Channel Audit:** Across `Fractal_64..512`, `BitRev_1024`, `StairT2B_256`, `NestedFun_256`, and simulated-annealing killers at `n = 128, 256`, the surviving interior-valley channel obeys **`t₂A_dvy_survived - 4·w₂ ≤ 0` with exact `0` excess everywhere**.
  - **Piece #2 (`T₂B`) Same-Side Bound:** `2·t₂B - 6·w₂ + ΔDistinctValEnvY ≤ 1` (`cw = 3`, `≤ +0.5` unscaled) achieves **`0` violations** across all `40,320` `n = 8` permutations, `BitRev_2048` (`+0.0`), `StairT2B_1024` (`+0.0`), `NestedFun_1024` (`+0.0`), `Fractal_512`, `ValTorture_k64`, `12,700` random permutations (`n ≤ 256`), and all 15 direct adversarial attacks.
  - **Unified All-in-One (`T₂A + T₂B`):** `(t₂A + t₂B) - 5·w₂ + ΔΦ_Unified ≤ 2` (`cw = 5` and `cw = 6`, pure integer with zero fractions) achieves **`0` violations** across every structured, exhaustive, random (`n ≤ 256`), and multi-start adversarial test run (`MAX = +2`; `+1` on `BitRev_2048`, `StairT2B_1024`, `NestedFun_1024`).
- **Unconditional Monotonicity, Half-Weight Refutation & Surviving-Twin Audit (`InterTwin k = 80..320`, `BossHybrid k = 80`, `8!` exhaustive, `n = 64..128` adversarial):**
  - **Honest Counterexample Refutations:** `InterTwin(k)` refutes half-weight `0.5·DistinctValEnvY` with linear divergence (`+22.5` at `k = 80`, `+74.0` at `k = 160`, `+102.5` at `k = 320`), while outer-edge surviving twins refute pure `DistinctValEnvY` without `EnvCocked` (`+14` at `n = 64`, `+16` at `n = 128`, `w₂ = 0`).
  - **Full-Weight Lock-and-Key Verification:** On the exact same `InterTwin(k = 320)`, `BossHybrid(k = 80)`, `8!` exhaustive, and adversarial sequences, all three unconditional monotonicity invariants (`out_h + ΔEnvCocked ≤ 2`, `kill_h + ΔDistinctValEnvY ≤ 2`, `non_adj_not_in_dvy == 0`), the surviving-twin bound (`surv_h - 3·w₂ ≤ 0`), and full-weight `Φ_Unified` (`cw = 5`, `≤ +2`) hold with **`0` violations**.
- **Wilber-2 Epoch Microscope & Multiplicity-Capped `Φ_K = EnvCocked + DVYCapK` Audit (`n = 8` exhaustive + `BitRev_1024` + `Crowded_n96_C` + direct `K = 1, 3` attacks up to `n = 128`):**
  - **Honest Epoch-Crowding Catch (`Crowded_n96_C`):** Packing 7 surviving twins into a single Wilber-2 epoch breaks `surv_h ≤ 3·w₂` (`8 > 3·2`) and `Φ₁` at `cw = 5` (`+3 > +2`).
  - **Multiplicity-Capped Resolution:** Both **`Φ₂ = EnvCocked + DVYCap2`** (`≤ +3` at `cw = 4, 5`, yielding `Greedy ≤ 13·OPT` / `15·OPT`) and **`Φ₁` at `cw = 6`** (`≤ +2`, yielding `Greedy ≤ 16·OPT`) pass `Crowded_n96_C`, `InterTwin(k = 80)`, `BitRev_1024`, `8!` exhaustive, random sweeps, and all direct adversarial attacks up to `n = 128` with **`0` violations**; Wilber-2 Epoch-0 stays `≤ 1` for both `surv` and `t₂B` everywhere tested.
- **Dual-Channel Three-Grid 1D Radon (`W₃`) + Wilber-2 (`W₂`) + Valley Potential Audit (`BitRev_2048`, `Stair_1024`, `InterTwin_k320`, `8!` exhaustive, `7,050` random up to `n = 256`, and 15 direct evolutionary killers up to `n = 256`):**
  - **Honest Separations:** Single-grid `W₁ + W₂ + Φ₁` fails (`+6` on `DualAtk_n96`) due to rigid Haar dyadic seams; zero-potential `W₃` alone fails (`+1,000` on `Stair_1024`, `+292` on `InterTwin_k320`).
  - **Seam-Free Dual-Channel Collapse:** Combining 3-shift Three-Grid `w₃(t)` + `w₂(t)` + `Φ₂` collapses `Stair_1024` (`+1,000 → +0`), `InterTwin_k320` (`+292 → +0`), and `BitRev_2048` (`+0`), achieving **`0` violations** across every structured, exhaustive, random (`n ≤ 256`), and direct adversarial test for `W₃ + W₂ + Φ₂ ≤ +3` (`Greedy ≤ 13·OPT`), `W₃ + 2·W₂ + Φ₂ ≤ +1` (`Greedy ≤ 13·OPT`), `W₃ + 2·W₂ + Φ₁ ≤ +2` (`Greedy ≤ 14·OPT`), and zero-slack **`2·W₃ + W₂ + Φ₂ ≤ +0`** (`Greedy ≤ 16·OPT`).
- **1-to-1 Three-Grid Radon-Cut Injection & `n = 512` Zero-Slack Kill-Test (`BitRev_2048`, `Stair_1024`, `InterTwin_k320`, `8!` exhaustive, `1,430` random up to `n = 512`, and multi-start evolutionary killers up to `n = 512`):**
  - **Exact Group-Credit Monotonicity & Arboral Exclusion:** Across `BitRev_2048`, `Stair_1024`, `InterTwin_k320`, all `40,320` `n = 8` permutations, and random sweeps up to `n = 256`, exact group-credit accounting confirms `out_h + ΔEnvCocked ≤ 2`, `kill₂ + ΔDVYCap2 ≤ 4`, and **`0` arboral empty-rectangle interloper violations** on every escaping hit.
  - **Zero-Excess Escaping-Hit Injection:** Across every structured, exhaustive (`8!`), random (`n ≤ 512`), and direct multi-start evolutionary attack up to `n = 512` (including direct attacks on exact group-credit `exact_surv₂ + t₂B - (w₃ + w₂)` at `n = 64, 128, 256`), **`(exact_surv₂ + t₂B) - (w₃ + w₂) ≤ +0`**, **`unmatched_scales - w₂ ≤ +0`**, **`(t₂A + t₂B) - w₃ - 2·w₂ + ΔΦ₂ ≤ +0`**, and **`(t₂A + t₂B) - 2·w₃ - w₂ + ΔΦ₂ ≤ +0`** hold with **`0` violations**.
- **Nested Multi-Hit Scale Microscope & Pure-`W₃` / Channel-Separation Audit (`BitRev_2048`, `Stair_1024`, `InterTwin_k320`, `8!` exhaustive, random up to `n = 512`, and 18 direct multi-hit evolutionary attacks up to `n = 256`):**
  - **Unconditional Type-2B Opposite-Side Source Law:** `0` violations everywhere tested — every left `t₂B` hit `(x, y)` has `perm[y] > x_t` (and right hit has `perm[y] < x_t`), proving why `cuts_span` restricted to `[min_esc_x, max_esc_x]` misses up to `+3` while full `w₃` (including cuts in `(x_t, perm[y])`) captures them.
  - **Pure-`W₃` Split Dominance & Half-`W₂` Tightening:** Across all structured, exhaustive (`8!`), random (`n ≤ 512`), constructive shielded-blocker gadgets (`k = 8..64`), and direct evolutionary attacks (`ATK_s2_w3`, `ATK_b_w3`, `ATK_esc_w3`, `ATK_W3+P2`), **`exact_surv₂ - w₃ ≤ +0`**, **`t₂B - w₃ ≤ +0`**, **`t₂B - (l_fun + r_fun) ≤ +0`**, and **`2(exact_surv₂ + t₂B) - (2w₃ + w₂) ≤ +0`** hold with **`0` violations**, while pure `W₃` alone without `W₂` reaches `esc - w₃ = +2` and `2W₃ + Φ₂ = +3` (confirming exact separation between pure `W₃`, pure `W₂`, and dual-channel `W₃ + W₂`).
- **Directional Three-Grid Radon-Cut Descent (`w₃ = w₃_R2L + w₃_L2R`) & `n = 512` Kill-Test (`BitRev_2048`, `Stair_1024`, `InterTwin_k320`, `8!` exhaustive, `955` random up to `n = 512`, and 16 direct directional evolutionary killers up to `n = 512`):**
  - **Exact Separations:** Single-grid `w₁` fails (`b - w₁ = +5` on `ATK_b_w3 n=128`), and one-directional channels without conservation fail (`lb - w₃_R2L = +2`, `rb - w₃_L2R = +2`, `rs₂ - w₃_R2L = +3`, `(lb + rs₂) - w₃_R2L = +5`).
  - **Zero-Violation Conservation:** Summing both crossing directions (`w₃ = w₃_R2L + w₃_L2R`) collapses every single attack up to `n = 512` back to **`0` violations**: **`t₂B ≥ 1 ⟹ w₃ ≥ 1`** (`0` violations), **`t₂B - w₃ ≤ +0`**, **`exact_surv₂ - w₃ ≤ +0`**, and **`unm_opp - w₂ ≤ +0`**.
- **Constructive One-Scale Shielding Refutation of Pure-`W₃` & Dual-Channel Necessity Audit (`OneScaleT2B_out/rev k = 8..64`, `Surv2Band/Walled/JumpWall k = 8..64`, `8!` exhaustive, random `n = 64..512`, and collision killers):**
  - **Honest Constructive Refutation of Pure-`W₃`:** Our 2-step recursive shielding gadget `OneScaleT2B_out(k)` stacks `k - 1` `t₂B` hits into a single dyadic band (`t₂B = 63, w₃ = 11` at `k = 64`), linearly refuting pure `t₂B ≤ w₃` (`b - w₃ = +4, +22, +52`) and naive constant finite-descent collisions (`coll = 32, 50`).
  - **Forced Outward Shielding & Exact Dual-Channel Lock:** Reversing the shields inward (`OneScaleT2B_rev_k64`) collapses `t₂B` from `63 → 1`, while outward shielding forces `w₂ = 2k - 1 = 127`, locking **`(exact_surv₂ + t₂B) - (w₃ + w₂) ≤ +0`**, **`(1, 2) ≤ +0`**, and **`(2, 1) ≤ +0`** with **`0` violations** across every constructive gadget, all `40,320` `n = 8` permutations, and random sweeps; `0` violations of unconditional opposite-side equal-or-taller `RightEnv` wall existence (`ly_before[r] ≥ y`, `r > x_t`) for every `exact_surv₂` hit.
- **Unconditional Type-2B Right-Left-Right Interleaving & Scale-Plus-Shield `n = 512` Kill-Test (`InwardStepStone k = 8..64`, `OneScaleT2B_out_k64`, `BitRev_2048`, `8!` exhaustive, random `n = 32..512`, and direct `esc_scale` / `esc_shield` killers up to `n = 512`):**
  - **Zero Interleaving Violations:** **`0 / 8,968` violations** of consecutive Type-2B right-left-right interleaving (`∃ r ∈ (y_j, y_{j+1})` with `perm[r] ≤ x_j < x_t`, forcing `2(m - 1)` strict crossings of `x_t`).
  - **Inward Stepping-Stone Anti-Dodge:** Attempting to move right sources inward via stepping stones (`InwardStepStone_k64`) still forces the stepping stones outward (`w₂ = 128`) and collapses `t₂B → 1`.
  - **Orthogonal Scale-Plus-Shield Ceiling:** Across all tests up to `n = 512`, **`esc_scale - w₃ ≤ +0`**, **`esc_shield_sided - w₂ ≤ +0`**, **`esc - (w₃ + w₂) ≤ +0`**, **`(1, 2) ≤ +0`**, and **`(2, 1) ≤ +0`** hold with **`0` violations** (unsided `esc_shield - w₂` reaches `+1` once on `ATK_esc_sh_w2 n=128` due to left/right bucket sharing).
- **Strict Single-Node Three-Grid LCA (`I_k`) & Within-Scale Epoch Audit (`OneScaleT2B_k64`, `BitRev_2048`, `8!` exhaustive, random `n = 32..512`, and direct `ATK_strictUnm` / `ATK_1sc1ep` killers up to `n = 512`):**
  - **Unconditional Half-A Collision Bound:** `0` left/right side collisions on any minimal-width Three-Grid LCA `I_k`; `ikColl ≤ 2` everywhere (strictly inside the unconditional `≤ 3` bound proved via `1/6`-padding, giving `matched_Ik ≤ 3·w₃` for all `n → ∞`).
  - **Strict Unmatched & Epoch Separation:** With zero `±2` scale fudge window, `strict_unm_Ik - w₂` reaches `+2` under direct `ATK_strictUnm` while **`strict_unm_Ik - 2·w₂ ≤ +0`** holds with **`0` violations** up to `n = 512`; within one `(side, k, ep)` bucket up to `3` escaping hits can co-occur (`ATK_1sc1ep`), while **`esc_sh_sided - w₂ ≤ +0`**, **`b_sh_sided - w₂ ≤ +0`**, and **`s2_sh_sided - w₂ ≤ +0`** all hold with **`0` violations** up to `n = 512`.
- **Unified `Φ₂`-Credit Accounting & Three-Tier Inward-Elevator / SameDir-Valley Clone Obstruction Audit (`InwElev_m1/m3/m4`, `AccVal_m4`, `SameDir_m3/m4` for `k = 8..64`, `BitRev_1024`, `8!` exhaustive, random `n = 64..256`):**
  - **Unconditional Monotonicity:** Across all `40,320` `n = 8` permutations, `BitRev_1024`, random sweeps, and every constructive gadget: **`out_all + ΔEnvCocked ≤ 2`**, **`kill₂_all + ΔDVYCap2 ≤ 4`**, and **`ΔΦ_same ≤ 2`** with **`0` violations**.
  - **Three-Tier Constructive Refutation Ladder:**
    - **Tier 1 (`InwElev_m1_k64`):** `t₂A = 1, t₂B = 63, w₃ = 5, w₂ = 2` linearly refutes uncredited escape `(s₂_a + t₂B) - (w₃ + w₂) = +56`, while unified `Φ₂` credit absorbs it completely (`ΔΦ₂ = -60`, `(1,1) = -3`, `(2,1) = -8`).
    - **Tier 2 (`InwElev_m3/m4_k64`, `AccVal_m4_k64`):** Adding `m = 3, 4` decoy clones per row saturates `DVYCap2` (`ΔΦ₂ = +2, +3`, `ΔΦ_uncap = +1`), linearly refuting `Φ₂` and uncapped `DVY` for EVERY constant `C` (`(1,1) = +61`, `(2,2) = +54`), while `Φ_same` absorbs both `InwElev_m4` and `AccVal_m4` (`ΔΦ_same = -62`, `p3s(2,1) = -6`).
    - **Tier 3 (`SameDir_m3/m4_k64`, `n = 2,276`):** Planting protected `(b_r, z_r)` pairs with `dr[z_r] = +1` inside every decoy gap keeps `Φ_same` saturated (`ΔΦ_same = +1`), linearly refuting `Φ₂ + Φ_same` for EVERY constant `C` (`p3s(2,1) = +55`, `(2,2) = +53`), while global amortized sums remain deeply bounded (`∑ tot = 4,484`, `∑ W₃ = 11,362`, `∑ W₂ = 2,823`, ratio `0.3161`).
- **Creation-Row Type-Transition Charging & `T₂A`-Only Clone-Elevator Audit (`T2A_V5_inw_m4_k64`, `SameDir_m4_k64`, `B2B_Funnel_k64`, `BitRev_2048`, `8!` exhaustive, random `n = 64..256`, and `13,500` evolutionary mutations):**
  - **Symmetric `T₂A`-Only Obstruction (`T2A_V5_inw_m4_k64`):** Proves the height-cap clone obstruction applies to `T₂A` alone (`t₂A = 65, s₂A = 64, t₂B = 0, w₃ = 5, w₂ = 2, ΔΦ₂ = +3`, `(1,1) = +61`), while all 64 creation rows cross `x_t` with `crW3 = 552`, `ColAlt(x_t) = 130`, and global `T₂A / W₃ = 1,027 / 5,247 = 0.1957 < 1/5`.
  - **Zero-Violation Global Creation-Chain Invariants:** Across all `40,320` `n = 8` permutations, `BitRev_2048`, `T2A_V5_m4_k64`, `SameDir_m4_k64`, `B2B_Funnel_k64`, `230` random sequences (`n ≤ 256`), and `13,500` hostile mutations: **`0` Disjoint Consumer-Interval violations**, **`0` violations of `t₂B ≥ 1 ⟹ w₂ ≥ 1`**, **`0` violations of `B_from_B ≤ W₂`** (tight at `132 ≤ 134` on `B2B_Funnel_k64`), and **`0` violations of `2·T₂A ≤ W₃`** (`max T₂A / W₃ = 0.3515` on `BitRev_2048`, `0.3163` under hostile evolution).
- **Two-Endpoint Max-Flow Orientability Audit (`G_BB` at `1·w₂` & `G_2A` at `w₃/2` across `B2B_DE_v8_k64`, `T2A_V5_m32_k32`, `SameDir_m4_k64`, `K_kr_k32_r32`, `BitRev_1024..16384`, `8!` exhaustive, `305` random up to `n = 256`, and hostile max-flow evolutionary killers):**
  - **Double-Elevator Per-Step Refutation (`B2B_DE_v8_k64`):** Stacks `b2b_L = 64` hits on one row with `w₃ = 5, w₂ = 2` (linearly refuting per-step `b2b_L ≤ C·(w₃ + w₂)` at `+57`), yet **two-endpoint max-flow orientability** achieves **`def(G_BB → 1·w₂) = 0`** and **`def(2·G_2A → 1·w₃) = 0`**!
  - **Universal Zero-Deficit Orientability:** **`def(G_BB → 1·w₂) = 0`** AND **`def(2·G_2A → 1·w₃) = 0`** across **every single sequence tested** — all `40,320` `n = 8` permutations, 32-clone `T2A_V5_m32_k32` (`n = 2,436`), multi-zone `K_kr_k32_r32` (`n = 2,420`), `B2B_DE_v8_k64` (with and without 64 extra disjoint consumers), `SameDir_m4_k64`, `B2B_Funnel_k64`, `BitRev_1024`, all `305` random permutations (`n ≤ 256`), and all hostile max-flow evolutionary killers; `BitRev_16384` scales to `T₂A / W₃ = 188,419 / 511,066 = 0.3687 < 3/8`.
- **Weighted Peeling Orientations, Unconditional `G_BB` Simplicity, & Hostile Obstructions (`8!` exhaustive, `T2A_V5_FarLeftP`, `K4_K22_W64`, `B2B_TrueHourglass`, `BitRev_256..1024`, `SameDir_m4_k64`, `3,830+` random, and `728,000+` evolutionary steps):**
  - **Unconditional Graph Laws:** **`0` Opposite-Side Access Ordering violations** (`p(t) < p(y)` for left-scan `T₂B`, `p(y) < p(t)` for right-scan `T₂B`), **`max_mult(G_BB) ≤ 1`** (`G_BB` is unconditionally simple), and **`|V_active(G_BB)| ≤ W₂(P)`** across every sequence tested.
  - **Three Constructive Obstructions:** `T2A_V5_FarLeftP(k, m = 4)` linearly refutes `Span-Shorter` on `G_2A` (`(k + 2)/5 = 66/5 = 13.20` at `k = 64`); explicit `n = 64` witness `K4_K22_W64` refutes `degeneracy(G_BB_L) ≤ 2` and `K_{2,2}`-freeness (`K_4` 3-core with `|V| = 4, |E| = 6, K_{2,2} = 2`, yet `∑ w₂ = 18 = 3·|E|`); `B2B_DE_v8_out(k)` (`out = 63, in = 64, w₂ = 2` at `k = 64`) and `B2B_TrueHourglass(k)` linearly refute pure source/consumer charging and time-extremal peeling `t_ext` (`(k - 1)/2 = 31/2 = 15.50` at `k = 32`).
  - **Unbroken General Weighted Peeling:** Across **every single exhaustive, structured, random, constructive killer, and evolutionary test**, general weighted peeling holds with **`BB_peel(any) ≤ 1`** (`1/1`) and **`2A_peel(any) ≤ 2/3`** (`0` violations).
- **Wilber-2 Multiplicity, `w₂ = 1` Contraction, & Betti Cycle-Excess Audit (`8!` exhaustive, `K4_K22_W64`, `BitRev_256`, `B2B_Funnel_k64`, `B2B_DE_v8_k64`, `SameDir_m4_k64`, `K_kr(8..64)`, `500` random `n ≤ 128`, and `220,000` targeted evolutionary hunt steps):**
  - **Zero Violations of Unconditional Laws:** `0` violations of `w₃(t) ≥ 3` (`t ≥ 1`), `t₂B(t) ≥ 2 ⟹ w₂(t) ≥ 2`, `w₂(v) = 1 ⟹ in_deg ≤ 1 ∧ out_deg ≤ 1 ∧ deg ≤ 2`, and `0` `w₂ = 1` vertices in any 2-core of `G_BB`.
  - **Betti Cycle-Excess & Densest-Subgraph Trees:** Across all structured torture gadgets (including `K4_K22_W64`), the exact Dinic densest induced subgraph `S*` of `G_BB` is a **tree** with `|E(S*)| = |V(S*)| - 1` and `W₂(S*) = |V(S*)|`; on every 2-core across `220,000` targeted evolutionary steps (`n = 48, 64, 96`), `min w₂ ≥ 2` and `β₁ - ∑(w₂ - 1) ≤ -2` (`-20` on `K4_K22_W64`).
  - **Honest `9LCA` Greedy Collision Separation:** On `K_kr(k, r)` for `(8, 8) .. (64, 32)`, greedy `9LCA` flip-node collisions grow `1 → 2 → 3 → 5` (`comb / w₃ = 1.389`), separating naive local `9LCA` charging from exact flow density (`≤ 0.296`) and weighted peeling (`≤ 2/3`).
- **Parallel Diamond Forcing, Empty-Core Closure, & 3-Core Hybrid Peeling Audit (`T2A_V5_m4/m32`, `FarLeftP_k64`, `K_kr(64, 32)`, `BitRev_256..2048`, `SameDir_m4_k64`, `B2B_DE_v8_k64`, `K4_K22_W64`, `500` random `n ≤ 128`, and `150k` targeted evolutionary steps):**
  - **Automatic `13·OPT` Empty-Core Closure:** `T2A_V5_m4_k64`, `T2A_V5_m32_k32` (`n = 2,436`), `T2A_V5_FarLeftP_k64`, and `K_kr(64, 32)` (`n = 4,564`) ALL have an **empty `G_BB` 2-core** (`V = 0`) AND an **empty `G_2A` 3-core** (`V = 0`), placing all four torture families inside our unconditionally proved forest + 2-degenerate `13·OPT` theorem.
  - **Sharp 3-Core Peeling Ceiling (`≤ 1/2`):** Every non-empty `G_2A` 3-core across `BitRev_256..2048` (`V = 2,040, E = 17,401`), `SameDir_m4_k64` (`V = 317, E = 630`), `B2B_DE_v8_k64` (`V = 258, E = 573`), `K4_K22_W64`, `500` random perms, and `150k` evolutionary steps obeys **`2A_peel(3-core, w₃) ≤ 1/2`** (`0.500`), with **`miss9 = 0, coll9 = 1`** on every structured 3-core.
  - **Parallel Diamond & 2-Core Boundary:** `0` Parallel Diamond reusable-column violations across all tests; dedicated `150k` evolution refutes one-sided 2-core degree bounds (`out/w₂ = 2.0, in/w₂ = 1.5`) while `β₁(2-core) - ∑(w₂ - 1) ≤ -2` remains unbroken.
- **Universal Triangle Laws, Contracted 2-Core `|E| ≤ 2|V|` Floor, & Subsequence-`W₃` Separation Audit (`8!` exhaustive, `K4_K22_W64`, `BitRev_256..2048`, `600` random `n ≤ 128`, and `90k` targeted evolutionary steps):**
  - **Zero Triangle Violations:** `0` mixed-2-1 triangles and `triMinW2 ≥ 2` across all tests (`K4_K22_W64`: `6` triangles, all `w₂ ≥ 2`; exact tight `C_3` witness `V=3, E=3, W₂=6`, `K_4 - e` witness `V=4, E=5, W₂=9`).
  - **Contracted 2-Core Average-Degree Ceiling:** Across all tests, `max |E(H')| / |V(H')| = 1.667 < 2.0` (`|E|/W₂ ≤ 0.538`) and `2·|V(H')| ≤ W₂(H')` holds with `0` violations.
  - **Honest Subsequence-`W₃` Separation:** Targeted evolution pushes `2·|E(H₃)| / W₃(P|_{H₃})` to `1.333 > 1` at `n = 48` (honestly refuting the subsequence-only shortcut), while `2·|E(H₃)| / fullW₃(H₃)` holds at `≤ 0.703` (`BitRev_2048`) everywhere.

---

## Reproducing All Checks

```bash
cd dynamic-optimality
./verify.sh
```

Or individually:
- **Full Mathlib4 v4.36.0 build:**
  ```bash
  lake exe cache get
  lake build
  ```
- **Pure-Rust (`-O`) exact verifier suite:**
  ```bash
  cargo build --release --manifest-path verification/Cargo.toml
  ```

---

## Scientific Scope and Open Boundaries

See [`docs/PROGRESS_DOSSIER.md`](docs/PROGRESS_DOSSIER.md) for the complete mathematical dossier, verified theorem inventory, and exact open boundaries currently under investigation.
