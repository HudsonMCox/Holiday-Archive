# P vs NP — Formal Lean 4 & Exact Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization and **Zero-Dependency Pure-Rust (`-O`, exact `𝔽₁₀₁`, `𝔽₂`, FWHT, and cyclic Jacobi-SVD)** verification suite across foundational complexity barriers and three active research fronts on central open sub-problems of **P vs NP**:

1. **Front #1 (`VP vs VNP` — Permanent vs. Determinant):** Non-flattening geometric complexity theory (GCT) invariants, apolar-ideal Betti numbers, stabilizer Lie algebra orbit dimensions, nonlinear Veronese and Plücker Hessian syzygies, padding-decoupled Log-Hessians, Killing-orthogonal algebraic branching programs (ABPs), singular-locus Hessian rank bounds, and pure-bilinear null-block left-kernel obstructions.
2. **Front #2 (`NEXP ⊄ TC⁰` — Constant-Depth Threshold Circuits & Williams `CAPP`):** Balanced vs. exponential threshold weight dichotomy, regular `MAJ ∘ MAJ` `#SAT` pruning and communication-rank walls, Newman rational sign approximations, rank-1 exponential-sum and Laplace–Newman factorizations, Servedio critical-index branching, monotone Chebyshev (`C₅`, `C₇`) depth-`2..5` compression, and Layer-2 Goldmann–Håstad–Razborov (GHR) resolvent analysis.
3. **Front #3 (Superlinear Boolean Circuit Lower Bounds — Beyond `3.1n` and `MC(f) > n`):** Non-additive DAG potentials, multiplicative complexity and algebraic immunity, exact `𝔽₂` idempotence exponential capacity law, exact `4m`-gauge circuit-manifold tangent dimension, constructive cubic vanishing-ideal witnesses, `𝔽₂` Hankel power-of-2 bounds, disjoint-support quadratic-substitution elimination, fan-in-2 `B₂` Paar-CSE minimax bounds, and two-step coupled gate elimination with global charging.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 38 Lean 4 modules (**639 kernel-verified theorems**).
- **100% clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`, or `[propext]`).
- **Zero external Rust crates** across all 38 exact Pure-Rust (`-O`) numerical and algebraic verifiers.

> **Status:** Active, continuously updated mathematical archive. **P vs NP remains open**; every verified theorem, empirical law, and remaining structural boundary is documented in detail below and in [`docs/PROGRESS_DOSSIER.md`](docs/PROGRESS_DOSSIER.md).

---

## Directory Structure

```text
p-vs-np/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated Lean hygiene, Lake & Pure-Rust verifier
├── lean/
│   ├── PvsNP.lean                                  # Root barrel module importing all 38 formal suites
│   └── PvsNP/
│       ├── Foundation/                             # 7 foundational suites (162 theorems)
│       │   ├── PnPSubproblems.lean
│       │   ├── FullPnPLadder.lean
│       │   ├── HardPnPWalls.lean
│       │   ├── VPvsVNPWitness.lean
│       │   ├── VPvsVNPNonFlat.lean
│       │   ├── VPvsVNPAutonomous.lean
│       │   └── VPvsVNPCorank2.lean
│       ├── Front1_VPvsVNP/                         # 11 rounds (176 theorems)
│       │   ├── Round1_Corank3Plucker.lean          # Complete 3-stratum Corank-3 classification & Plücker quadrics
│       │   ├── Round2_FullPolyVeronese.lean        # C3-ZeroRow d=9 threshold & degree-6 S_(2,2,2) plethysm
│       │   ├── Round3_LogHessianJointJ5.lean       # Log-Hessian cnull=n, Killing orthogonality & Joint (J4,J5)
│       │   ├── Round4_KillingABP.lean              # Exact m*(3)=7 (Grenet), m*(4)>=10 & outer-width h2 law
│       │   ├── Round5_StrengthJacYoung.lean        # Singular-locus triple-bottleneck m*(4)>=13 & Pfaffian-Plücker
│       │   ├── Round6_SingPencilOrderK.lean        # DDF irreducibility: m*(4)>=14, m*(5)>=23, universal n^2-2
│       │   ├── Round7_ExactGrenetM15.lean          # Exact Grenet optimality m*(4)=15=2^4-1 & M_split=C(n,k)
│       │   ├── Round8_UniversalLeftKernel.lean     # Universal (n-2) left-kernel law 2n^2-7n+10 & Sym_0(n) codim-r
│       │   ├── Round9_UnconditionalM25.lean        # Unconditional m*(5)>=25 (2x MR) closure & padded syz_{2,0}=C(n+1,2)^2
│       │   ├── Round10_AtkinsonLloydDepadded.lean  # 3/4 Atkinson-Lloyd (2,5) refutations & de-padded syzygy invariance
│       │   └── Round11_Stratum2BClosure.lean       # Complete 4/4 closure of split (2,5) via P^1 x Gr(3,5) & homog Det_m jets
│       ├── Front2_NEXPvsTC0/                       # 8 rounds (122 theorems)
│       │   ├── Round1_WeightDichotomy.lean         # Balanced vs exponential weight dichotomy in #SAT pruning
│       │   ├── Round2_RegularMaj2Barrier.lean      # Regular MAJ o MAJ communication-rank walls vs deg-3 PTF
│       │   ├── Round3_WilliamsCappNewman.lean      # Newman deg-4 rational CAPP < 1/6 on 72/72 rows
│       │   ├── Round4_ExpSumRankCapp.lean          # Rank-1 ExpSum bypassing common-denominator blowup
│       │   ├── Round5_LaplaceNewmanUnified.lean    # Unified multi-scale Laplace-Newman rank-1 CAPP
│       │   ├── Round6_ServedioDepth3.lean          # Servedio+LN 2^n carry closure & Depth-3 poly-middle law
│       │   ├── Round7_DepthDGhrFrontier.lean       # Depth 2..5 monotone C_5 compression & Layer-2 GHR isolation
│       │   └── Round8_Layer2GhrResolvent.lean      # Calibrated C_7 Depth 2..5 closure & Layer-2 GHR resolvents
│       └── Front3_CircuitBarrier/                  # 12 rounds (179 theorems)
│           ├── Round1_NonAdditiveDAG.lean          # Non-additive DAG potentials & bottleneck cut energy
│           ├── Round2_AdversarialMCAI.lean         # Multiplicative complexity, algebraic immunity & telescoping
│           ├── Round3_ExpCapacityLaw.lean          # Exact F_2 idempotence law Q_max = min(C(n,2), 2^(m+1)-m-3)
│           ├── Round4_TangentManifold4m.lean       # Exact 4m gauge Lie algebra & tangent dim 2mn+m^2-2m+n+1
│           ├── Round5_VanishingIdealHankel.lean    # Cubic witness det(B_3x3) in I_3 & F_2 Hankel 2^(m+1) law
│           ├── Round6_ResilientHankelHybrid.lean   # Affine-resilient F_2 Hankel hybrid thresholds beyond n/2
│           ├── Round7_QuadSubstDisperser.lean      # Quadratic-substitution dispersers & degree-doubling bounds
│           ├── Round8_B2XorMcMinimax.lean          # Fan-in-2 B_2 Paar-CSE minimax bounds exceeding 3.1n
│           ├── Round9_InterleavedB2Lower.lean      # Interleaved/streaming B_2 vs QuadDisp_n & Li-Yang induction
│           ├── Round10_B2MotifQuadElim.lean        # Local B_2 motif minimax (+1.0 jump) & disjoint-support R_disj
│           ├── Round11_TwoStepCounterMotifs.lean   # Two-step coupled elimination (3.50/step) & global charging
│           └── Round12_GlobalChargingD1D2.lean     # 10/10 D1/D2 closure (4.0-8.0/step) & MC budget squeeze c*=3.165
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`p_vs_np_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/                                    # 38 Pure-Rust (-O) exact F_101 / F_2 / FWHT / Jacobi-SVD verifiers
│   └── results/                                    # Reproducible JSON & CSV numerical audit logs (43 files)
└── docs/
    └── PROGRESS_DOSSIER.md                         # Complete mathematical dossier, round-by-round results & open boundaries
```

---

## Formal Lean 4 Modules (639 Kernel-Verified Theorems, `0 sorry`)

| Suite / Front | Modules | Verified Theorems | Key Machine-Checked Results |
| :--- | :---: | :---: | :--- |
| **Foundation** (`PvsNP.Foundation.*`) | 7 | **162** | Cook–Levin, Karp–Lipton, relativization, Razborov–Rudich natural proofs, algebrization, Williams `#SAT`, and GCT barrier ladder; exact `Θ(n⁵)` `SPD_{n-2,1}` rank gap; Grenet `7×7` cubic Koszul `p = 2` surpassing Mignon–Ressayre (`85 > 72`); exact `SL₂ × SL₂ × GL_r` Corank-2 orbit dimension law `4Nr - r² - 6`; 12-variable Cauchy–Binet identity; quantified LSC and USC `VP ≠ VNP` separation templates; `14×` `6×6` integer SOS positivity certificates. |
| **Front #1: `VP vs VNP`** (`PvsNP.Front1_VPvsVNP.*`) | 11 | **176** | Complete 3-stratum Corank-3 stabilizer classification; `C3-ZeroRow` exact `d = 9` threshold; degree-6 `Sym³(Sym²)` plethysm; Log-Hessian padding decoupling and `cnull = n` commutant kernel; **exact Grenet optimality `m*(3) = 7` and `m*(4) = 15 = 2⁴ - 1`** over all layered Killing-orthogonal ABPs; universal `(n - 2)` left-kernel bound `2n² - 7n + 10`; **unconditional `m*(5) ≥ 25 = 2×` Mignon–Ressayre across all splits**; **complete `4/4` Atkinson–Lloyd closure of split `(2, 5)` at `w₂ = 7` on `Perm₅`** (`(2B) → w₂ ≥ 11` via `ℙ¹ × Gr(3, 5)` pencil restriction); quadric left-kernel factorization for `(5, 2)`; exact padded-to-depadded syzygy invariance `C(n + 1, 2)²`; and degree-preserving homogeneous `Det_m` jet corank ladder. |
| **Front #2: `NEXP ⊄ TC⁰`** (`PvsNP.Front2_NEXPvsTC0.*`) | 8 | **122** | Quantified 2-argument `¬ ∃ k c` Williams `#SAT`, `< 1/6` `CAPP`, arbitrary-weight `THR ∘ THR`, and Depth-`d` `TC⁰_d` non-containment bridges; Parseval/Markov concentration; Hadamard `IP₂` Lindsey isometry; Newman 2/3-pole partial fractions; common-denominator `D(k) = k·d` barrier vs. linear-in-`k` rank-1 ExpSum `2kL`; Eckart–Young SVD truncation and Pareto bounds; Servedio tail-energy decay; monotone degree-5 `C₅(u)` and degree-7 `C₇(u)` Chebyshev derivative positivity and root factorizations; variance-preserving rescaling closing Depth `2..5` pointwise PTF drift (`< 1/6` on `16/16` rows); and Newman/Zolotarev resolvent pole bounds for Layer-2 GHR parity ladders. |
| **Front #3: Circuit Barrier** (`PvsNP.Front3_CircuitBarrier.*`) | 12 | **179** | Gate-elimination induction engines and `Finset.range` sums; exact `𝔽₂` idempotence capacity law (`45 < 56` at `m = 5`); exact circuit parameter count `m(2n + m + 1)` and `4m` gauge-shift absorption; 12-variable bipartite `3×3` determinant witness in `I₃(M_{n,1})`; Hilbert vanishing-ideal `¬ ∃` superlinear `MC` refutation; hybrid `MC > n` threshold theorems; fan-in-2 `B₂` Paar-CSE minimax bounds exceeding `3.1n`; bounded-width streaming Hankel ceilings (`2⁴ < 23` for `QuadDisp₁₂`); disjoint-support non-chaining `deg ≤ 2` quadratic elimination (`R_disj = 0.500n–0.583n`); two-step coupled elimination lifting `28/30` motifs to `3.50/step`; and **three-step coupled resolution of all `10/10` expanded `D1/D2` topologies (`4.0–8.0/step`) with global `MC ≥ 0.50n` budget-squeeze fixed point `c* ≈ 3.165 > 3.10`**. |

---

## Key Headline Laws Established and Verified

1. **Universal Interior-Split Killing-Orthogonal ABP Lower Bound (Front #1 — `VP vs VNP`):**

$$
m(n) \ge 1 + 2n + (n - 3)(2n - 3) = 2n^2 - 7n + 10 \qquad (m^*(3) = 7,\; m^*(4) = 15,\; m^*(5) \ge 25)
$$

2. **Exact `𝔽₂` Circuit-Manifold Gauge and Tangent Dimension Law (Front #3 — Circuits):**

$$
\dim \mathfrak{g}_{\mathrm{circuit}}(n, m) = 4m, \qquad \dim T_C \mathcal{M}_{n,m} = \min\!\big(2^n,\; 2mn + m^2 - 2m + n + 1\big)
$$

3. **Unified Multi-Scale Laplace–Newman Rank-1 Sign Factorization (Front #2 — `NEXP ⊄ TC⁰`):**

$$
\operatorname{sign}(u) \approx \sum_{r=1}^{m} \frac{\alpha_r u}{u^2 + \beta_r^2} = \sum_{r=1}^{m} \alpha_r \int_0^\infty e^{-\beta_r t} \sin(tu)\,dt \approx \sum_{\ell=1}^{L} w_\ell \sin(t_\ell u)
$$

---

## Exact Numerical Verification Highlights (Pure Rust `-O`, Zero External Crates)

1. **Front #1 — `VP vs VNP` Exact `𝔽₁₀₁` and `𝔽₁₇` Verifiers (`gct_*_oracle.rs`):**
   - **All 3 maximal Corank-3 strata separated for all `m → ∞`:** `C3-Skew` (`ver6 = 225/231`, `ver7 = 294/406`), `C3-Block22` (`ver7 = 350/406`), and `C3-ZeroRow` (`ver9 = 903/1035` vs. `Perm₅ = 1035/1035`; `40.65×` syzygy gap `813` vs. `20` at fixed `h₂ = 60`).
   - **Log-Hessian Padding Decoupling and Commutant Law:** `270/270` exact `10×10` Log-Hessian match and zero `(X, z)` cross-block on Grenet `7×7` vs. `z⁴ · Perm₃`; exact `rk([M₁, M₂]_log(Det_n)) = n² - n` for `n = 3, 4, 5` (`6, 12, 20` vs. `Perm`: `8, 16, 24`).
   - **Killing-Orthogonal ABP Thresholds, Complete `(2, 5)` Closure, and Homogeneous `Det_m` Jets:** Exact `m*(3) = 7` and `m*(4) = 15 = 2⁴ - 1`; `443,705`-point `ℙ⁴(𝔽₁₇)` scan verifying `min_{u ≠ 0} rk(C_Z(u)) = n - 2`; unconditional **`m*(5) ≥ 25 = 2×` Mignon–Ressayre across all splits**; **complete `4/4` Atkinson–Lloyd closure of split `(2, 5)` at `w₂ = 7` on `Perm₅`** (`(2A) ≥ 9`, `(2B) ≥ 11` across all 5 generic and adversarial classes via `ℙ¹ × Gr(3, 5)` restriction, `(2C) ≥ 8`, `(2D) ≥ 10`); `50/50` exact quadric left-kernel rank-2 factorization on `Q_{01}`; exact padded-equals-depadded syzygy invariance `C(n+1, 2)²` (`36, 100`); and exact degree-`n` homogeneous `Det_m` jet corank ladder (`m = 5`: `100 → 80 → 68`, `m = 6`: `136 → 136 → 110`).
2. **Front #2 — `NEXP ⊄ TC⁰` Exact FWHT and Cyclic Jacobi-SVD Verifiers (`tc0_*_oracle.rs`):**
   - **Weight Dichotomy (`n = 14, k = 16`):** Exponential weights increase `#SAT` pruning (`23.2% → 76.1%`) and `W_{≤3}` (`0.559 → 0.838–0.912`), isolating regular balanced `MAJ ∘ MAJ` as the hard core.
   - **Unified Multi-Scale Laplace–Newman and Servedio Preprocessing:** Reduces GHR error from `0.499` (uniform Fourier) to `0.0189 ≪ 1/6` at `L = 3` (`32×` 99%-energy SVD compression), and achieves `CAPP = 0.0173–0.0510 ≪ 1/6` on `16/16` worst-case `2^n` carry-chain hybrids.
   - **Depth `2..5` Calibrated `C₇` Closure and Layer-2 GHR Resolvents:** Variance-calibrated monotone degree-7 Chebyshev `C7Norm` (strictly circuit-derived calibration) achieves pointwise `PTFErr < 1/6` across all `16/16` regular rows through Depth 5 (`0.0760` at `d = 4`, `0.1422` at `d = 5`, `3.15×` SVD compression vs. `72%–94%` for all-sine) and `6.3×` compression on arbitrary-weight Depth-3 `arb3`. On adversarial Layer-2 GHR parity ladders (`ghr3`), pole-clustered rational resolvents achieve `W1RatPTF = 0.00342` (`48×` below `1/6`), while exact SVD analysis establishes the Eckart–Young output-rank floor (`TrueSVD99 = 77.9%`) alongside exponential Layer-1 pre-activation compression (`ZL1SVD99: 60.4% → 40.6% → 24.0% → 19.8%`, `5.05×` at `n = 14`).
3. **Front #3 — Superlinear Boolean Circuit Barrier Exact `𝔽₂` and `𝔽₁₀₁` Verifiers (`circuit_*_oracle.rs`):**
   - **Exact `𝔽₂` Idempotence Capacity Law:** `Q_max(n, m) = min(C(n, 2), 2^(m+1) - m - 3)` (`m = 5 → 56 > 45`), explaining `O(log n)` saturation of single-function degree-2 flattenings.
   - **Exact Circuit-Manifold Tangent and Gauge Law (`22/22` exact over `𝔽₁₀₁`):** `dim g_circuit = 4m`, `dim T_C M_{n,m} = min(2^n, 2mn + m² - 2m + n + 1)` (`249 < 256` even at `m = 10 > n = 8`, `219/1024` at `n = 10, m = 8`).
   - **Constructive Cubic Witness, `B₂` Minimax, Disjoint-Support Quadratic Elimination, and Global Charging:** Unique `det(B_{3×3}) = 0 ∈ I₃(M_{n,1})` (`32/32` unseen); `Hybrid_M3xExp` reaches `MC ≥ 0.600n`; `AdvSuperHardDAG` requires `4.58–8.73n ≫ 3.1n` in fan-in-2 `B₂`; `0/36` interleaved/streaming/hill-climbing `B₂` circuits up to `4.0n` match `QuadDisp_n` (`> 2.2`-bit gap); disjoint-support non-chaining (`deg ≤ 2` invariant) achieves `R_disj = 0.500n–0.583n`; and two-/three-step coupled elimination resolves all `10/10` expanded `D1/D2` topologies (`4.0–8.0/step`, isolating only depth-`≥ 4` pure-XOR `fo = 2` lattices `D3`), establishing the `MC ≥ 0.50n` budget-squeeze fixed point `c* ≈ 3.165 > 3.10`.

---

## Reproducing All Checks

```bash
cd p-vs-np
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

See [`docs/PROGRESS_DOSSIER.md`](docs/PROGRESS_DOSSIER.md) for the complete round-by-round mathematical dossier, verified theorem inventory, and exact open boundaries currently under investigation.
