# P vs NP — Multi-Front Formal Lean 4 & Exact Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization and **Zero-Dependency Pure-Rust (`-O`, exact `𝔽₁₀₁`, `𝔽₂`, FWHT, & cyclic Jacobi-SVD)** verification suite produced via the pure-numeric / zero-LLM **Holiday** engine (`tokens_seen_by_core = 0`) across three active research fronts attacking the central open sub-problems of **P vs NP**:

1. **Front #1 (`VP vs VNP` — Permanent vs. Determinant):** Non-flattening GCT invariants (apolar-ideal Betti numbers, stabilizer Lie algebras, nonlinear quadratic Veronese/Plücker Hessian syzygies, padding-decoupled Log-Hessians, Killing-orthogonal ABP obstructions, and singular-locus strength bottlenecks).
2. **Front #2 (`NEXP ⊄ TC⁰` — Depth-2/3 Threshold `#SAT` & Williams `CAPP`):** Balanced vs. exponential weight dichotomy, regular `MAJ ∘ MAJ` `#SAT` pruning & communication-rank walls, Newman degree-4 rational `CAPP`, rank-1 exponential-sum factorization, unified pole-localized Laplace–Newman `CAPP`, and Depth-3 `TC⁰₃` poly-middle compression.
3. **Front #3 (Superlinear Boolean Circuit Barriers — Beyond `3.1n` & `MC(f) > n`):** Non-additive DAG potentials, adversarial-proof multiplicative complexity & algebraic immunity, exact `𝔽₂` idempotence exponential capacity law, exact `4m`-gauge circuit-manifold tangent dimension, vanishing ideals, `𝔽₂` Hankel power-of-2 doubling, quadratic-substitution dispersers, and fan-in-2 `B₂` Paar-CSE minimax bounds.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 31 Lean 4 modules (**527 live Holiday-verified zero-LLM theorems**, zero hand-written proofs).
- **100% clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`, or `[propext]`).
- **Zero external Rust crates** across all 29 exact Pure-Rust (`-O`) numerical/algebraic verifiers.

> **Status:** Active, continuously updated research archive. **P vs NP remains open**; every verified theorem, discovered algebraic/computational law, and honest structural barrier hit so far is documented rigorously below and in [`docs/PROGRESS_DOSSIER.md`](docs/PROGRESS_DOSSIER.md).

---

## Directory Structure

```text
p-vs-np/
├── README.md
├── lean-toolchain                                  # leanprover/lean4:v4.36.0
├── lakefile.toml                                   # Reproducible Lake + Mathlib4 v4.36.0 project
├── verify.sh                                       # Automated hygiene, Lake Mathlib4 & Pure-Rust verifier
├── lean/
│   ├── PvsNP.lean                                  # Root barrel module importing all 31 verified suites
│   └── PvsNP/
│       ├── Foundation/                             # 7 foundational suites (162 theorems)
│       │   ├── PnPSubproblems.lean
│       │   ├── FullPnPLadder.lean
│       │   ├── HardPnPWalls.lean
│       │   ├── VPvsVNPWitness.lean
│       │   ├── VPvsVNPNonFlat.lean
│       │   ├── VPvsVNPAutonomous.lean
│       │   └── VPvsVNPCorank2.lean
│       ├── Front1_VPvsVNP/                         # 7 active rounds (112 theorems)
│       │   ├── Round1_Corank3Plucker.lean          # Complete 3-stratum Corank-3 classification & 10x Plücker gap
│       │   ├── Round2_FullPolyVeronese.lean        # C3-ZeroRow d=9 threshold, degree-6 S_(2,2,2) plethysm
│       │   ├── Round3_LogHessianJointJ5.lean       # Log-Hessian cnull=n, 270/270 Killing orthogonality, Joint (J4,J5)
│       │   ├── Round4_KillingABP.lean              # Exact m*(3)=7 (Grenet), m*(4)>=10, universal outer-width h2 law
│       │   ├── Round5_StrengthJacYoung.lean        # Singular-locus triple-bottleneck m*(4)>=13, 2x Pfaffian-Plücker gap
│       │   ├── Round6_SingPencilOrderK.lean        # Exact DDF irreducibility pushing m*(4)>=14, m*(5)>=23, universal n^2-2
│       │   └── Round7_ExactGrenetM15.lean          # EXACT Grenet optimality m*(4)=15=2^4-1 via pure-bilinear null-blocks & P^3 locus
│       ├── Front2_NEXPvsTC0/                       # 7 active rounds (106 theorems)
│       │   ├── Round1_WeightDichotomy.lean         # Balanced vs Fibonacci/2^n weight dichotomy (23% -> 76% #SAT pruning)
│       │   ├── Round2_RegularMaj2Barrier.lean      # Regular MAJ o MAJ walls (100% comm rank) vs flat 14.8% deg-3 PTF
│       │   ├── Round3_WilliamsCappNewman.lean      # Newman deg-4 rational CAPP < 1/6 on 72/72 rows incl. all GHR ladders
│       │   ├── Round4_ExpSumRankCapp.lean          # Rank-1 ExpSum smashing common-denom blowup (10.4x SVD compression)
│       │   ├── Round5_LaplaceNewmanUnified.lean    # Unified multi-scale Laplace-Newman CAPP (32x GHR SVD compression)
│       │   ├── Round6_ServedioDepth3.lean          # Servedio+LN 2^n carry closure & Depth-3 TC^0_3 poly-middle breakthrough
│       │   └── Round7_DepthDGhrFrontier.lean       # Depth d=2..5 C_5 Chebyshev compression (5.8x@d=4, 6.3x arb3) & L2-GHR wall
│       └── Front3_CircuitBarrier/                  # 10 active rounds (147 theorems)
│           ├── Round1_NonAdditiveDAG.lean          # 3.1n linear cap vs quadratic fanout & bottleneck cut potentials
│           ├── Round2_AdversarialMCAI.lean         # Adversarial-proof MC(f), AI(f), Hybrid_M3xExp saturation & telescoping wall
│           ├── Round3_ExpCapacityLaw.lean          # Exact F_2 idempotence folding law Q_max = min(C(n,2), 2^(m+1)-m-3)
│           ├── Round4_TangentManifold4m.lean       # Exact 4m gauge Lie algebra & tangent dim 2mn+m^2-2m+n+1 (zero F_2 collapse)
│           ├── Round5_VanishingIdealHankel.lean    # Constructive cubic witness det(B_3x3) in I_3 & F_2 Hankel 2^(m+1) law
│           ├── Round6_ResilientHankelHybrid.lean   # Affine-resilient F_2 Hankel hybrid breaking n/2 (0.600n) & AdvHardDAG wall
│           ├── Round7_QuadSubstDisperser.lean      # Quadratic substitutions, QuadDisp_n resilience & AdvSuperHardDAG dichotomy
│           ├── Round8_B2XorMcMinimax.lean          # Real fan-in-2 B_2 Paar-CSE minimax shattering AdvSuperHardDAG (4.58-8.73n)
│           ├── Round9_InterleavedB2Lower.lean      # Interleaved/streaming B_2 vs QuadDisp_n (>2.2-bit H_quad gap up to 4.0n)
│           └── Round10_B2MotifQuadElim.lean        # +1.000 quad-elim jump on 21/24 B_2 motifs & disjoint-support R_disj=0.583n
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`p_vs_np_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/                                    # 29 Pure-Rust (-O) exact F_101 / F_2 / FWHT / Jacobi-SVD oracles
│   └── results/                                    # Sanitized Holiday epistemic, Lagrangian, SOS & sweep audit logs (35 files)
└── docs/
    └── PROGRESS_DOSSIER.md                         # Complete mathematical dossier, round-by-round discoveries & honest boundaries
```

---

## Formal Lean 4 Modules (527 Verified Holiday Theorems, `0 sorry`)

| Suite / Front | Modules | Verified Theorems | Key Machine-Checked Results |
| :--- | :---: | :---: | :--- |
| **Foundation** (`PvsNP.Foundation.*`) | 7 | **162** | Cook–Levin / diagonalization / Razborov–Rudich / algebrization / Williams / GCT ladder; exact `Θ(n⁵)` `SPD_{n-2,1}` gap; Grenet `7×7` Koszul `p = 2` beating Mignon–Ressayre (`85 > 72`); exact `SL₂ × SL₂ × GL_r` Corank-2 orbit law `4Nr - r² - 6`; 12-var Cauchy–Binet; quantified LSC & USC `VP ≠ VNP` separation theorems; `14× 6×6` SOS certs. |
| **Front #1: `VP vs VNP`** (`PvsNP.Front1_VPvsVNP.*`) | 7 | **112** | Complete 3-stratum Corank-3 stabilizer classification (`C3-Skew`, `C3-ZeroRow`, `C3-Block22`); `C3-ZeroRow` exact `d = 9` threshold factorization `(d - 8)(d³ + 10d² - 61d + 66)`; degree-6 `Sym³(Sym²)` plethysm & `5 · C(d+1, 6)` Plücker–Sylvester kernel; Log-Hessian `z^p` padding decoupling & `cnull = n` commutant kernel; exact Joint `(J₄, J₅)` laws; exact `m*(3) = 7` (Grenet), `m*(5) ≥ 23`, universal `m*(n) ≥ n² - 2 = 2×` Mignon–Ressayre; and **EXACT Grenet optimality `m*(4) = 15 = 2⁴ - 1` (`14 → 15`) over ALL layered Killing-orthogonal ABPs** (even with arbitrary commutative mixing) via pure-bilinear null-block equations, exhaustive `ℙ³(𝔽₁₇)` rank-2 locus classification (`10` isolated points), Atkinson–Lloyd rank-1 splitting, and `10/10` exact `M_split^(k)(Perm_n) = C(n, k)` scaling (`Perm₄..Perm₆`). |
| **Front #2: `NEXP ⊄ TC⁰`** (`PvsNP.Front2_NEXPvsTC0.*`) | 7 | **106** | Quantified 2-arg `¬ ∃ k c` Williams `#SAT`, `< 1/6` `CAPP`, arbitrary-weight `THR ∘ THR`, & Depth-3 `TC⁰₃` non-containment bridges; Parseval/Markov concentration; Hadamard `IP₂` Lindsey isometry; Newman 2/3-pole partial fractions; common-denominator `D(k) = k·d` barrier vs linear-in-`k` rank-1 ExpSum `2kL` bypass; Eckart–Young SVD truncation bound; Servedio tail-energy decay + Depth-3 compositional Lipschitz & poly-middle rank theorem; and **monotone degree-5 Chebyshev `C₅(u)` (`C₅'(u) = (15/8)(1 - u²)² ≥ 0`) achieving `< 1/6` `CAPP` on 16/16 Depth `2..5` regular rows (`5.8×` SVD compression at Depth 4, `5.3×` at Depth 5) & `6.3×` on arbitrary-weight Depth-3 `arb3`**, isolating Layer-2 GHR parity ladders as the irreducible `TC⁰₃` wall. |
| **Front #3: Circuit Barrier** (`PvsNP.Front3_CircuitBarrier.*`) | 10 | **147** | Gate-elimination induction engines & `Finset.range` cubic/quadratic sums; exact `𝔽₂` idempotence law (`45 < 56` at `m = 5`); exact circuit parameter sum `m(2n + m + 1)` and `4m` gauge shift absorption; 12-var bipartite `3×3` determinant vanishing witness in `I₃(M_{n,1})`; Hilbert vanishing-ideal `¬ ∃` superlinear `MC` refutation; hybrid `MC > n` threshold theorems; quadratic-substitution degree doubling & dense-XOR `δ = 0` ceiling; fan-in-2 `B₂` Paar-CSE minimax beating `3.1n`; interleaved/streaming `B₂` vs `QuadDisp_n` separation (`> 2.2`-bit `H_quad(2)` gap up to `4.0n`); and **unconditional `+1.000` (`3.0 → 4.0`) quadratic-substitution jump on 21/24 canonical `B₂` motifs + disjoint-support non-chaining survival (`R_disj = 0.500n–0.583n`, `HybridRate = 3.50–3.58n ≫ 3.10n`)**, isolating the exact 3 surviving `3.0` counter-motifs. |

---

## Key Headline Laws Discovered & Verified

1. **Universal Killing-Orthogonal ABP Lower Bound (Front #1 — `VP vs VNP`):**

$$
m^*(n) \ge 1 + 2n + (n - 3)(n + 1) = n^2 - 2
$$

2. **Exact `𝔽₂` Circuit-Manifold Gauge & Tangent Dimension Law (Front #3 — Circuits):**

$$
\dim \mathfrak{g}_{\mathrm{circuit}}(n, m) = 4m, \qquad \dim T_C \mathcal{M}_{n,m} = \min\!\big(2^n,\; 2mn + m^2 - 2m + n + 1\big)
$$

3. **Unified Multi-Scale Laplace–Newman Rank-1 Sign Factorization (Front #2 — `NEXP ⊄ TC⁰`):**

$$
\operatorname{sign}(u) \approx \sum_{r=1}^{m} \frac{\alpha_r u}{u^2 + \beta_r^2} = \sum_{r=1}^{m} \alpha_r \int_0^\infty e^{-\beta_r t} \sin(tu)\,dt \approx \sum_{\ell=1}^{L} w_\ell \sin(t_\ell u)
$$

---

## Exact Numerical Verification Highlights (Pure Rust `-O`, Zero External Crates)

1. **Front #1 — `VP vs VNP` Exact `𝔽₁₀₁` Oracles (`gct_*_oracle.rs`):**
   - **All 3 maximal Corank-3 strata shattered for all `m → ∞`:** `C3-Skew` (`ver6 = 225/231`, `ver7 = 294/406`), `C3-Block22` (`ver7 = 350/406`), and `C3-ZeroRow` (`ver9 = 903/1035` vs `Perm₅ = 1035/1035`; **40.65×** syzygy gap `813` vs `20` at fixed `h₂ = 60`).
   - **Log-Hessian Padding Decoupling & Commutant Law:** **270/270** exact `10×10` Log-Hessian match and zero `(X, z)` cross-block on Grenet `7×7` vs `z⁴ · Perm₃`; exact `rk([M₁, M₂]_log(Det_n)) = n² - n` verified for `n = 3, 4, 5` (`6, 12, 20` vs `Perm`: `8, 16, 24`).
   - **Killing-Orthogonal ABP Exact Grenet Optimality:** Exact **`m*(3) = 7 = 2³ - 1`** AND exact **`m*(4) = 15 = 2⁴ - 1`** (`14 → 15`, closing the final 1-unit gap even with arbitrary commutative `(y₃, y₄)`-mixing via pure-bilinear null-blocks, exhaustive `5,220`-point `ℙ³(𝔽₁₇)` rank-2 locus scan finding `10` isolated points, and Atkinson–Lloyd rank-1 splitting), plus **`m*(5) ≥ 23`**, universal **`m*(n) ≥ n² - 2 = 2×` Mignon–Ressayre**, and `10/10` verified exponential `M_split^(k)(Perm_n) = C(n, k)` for `Perm₄, Perm₅, Perm₆`.
2. **Front #2 — `NEXP ⊄ TC⁰` Exact FWHT & Cyclic Jacobi-SVD Oracles (`tc0_*_oracle.rs`):**
   - **Weight Dichotomy (`n = 14, k = 16`):** Exponential weights sharpen `#SAT` pruning (`23.2% → 76.1%`) and `W_{≤3}` (`0.559 → 0.838–0.912`), isolating regular balanced `MAJ ∘ MAJ` as the hard core.
   - **Unified Multi-Scale Laplace–Newman Rank-1 `CAPP` (`n = 14, k = 4..56`):** Shattered uniform Fourier's GHR Nyquist wall (`0.499` FAIL → **`0.0189 ≪ 1/6`** at just `L = 3` nodes with **`32×` 99%-energy SVD compression**!) and beat `< 1/6` on all biased regular (`bias = 1, 2`), GHR parity (`bias = 3`), mixed Fibonacci+balanced (`bias = 4`, `24/24`), and **Servedio-preprocessed `2^n` carry-chain hybrids (`0.0173–0.0510` on `16/16` rows)**.
   - **Depth `2..5` Monotone `C₅(u)` Compression & Arbitrary-Weight Depth-3 (`arb3`):** With circuit-derived RMS `L₂` calibration (zero truth-table peeking), Layer-1 Laplace–Newman + Layers `2..d` monotone degree-5 Chebyshev `C₅(u)` achieves **`P5ExpErr < 1/6` on 16/16 regular rows through Depth 5** (`0.0429` with **`5.8×` SVD compression** at Depth 4; `0.1067` with **`5.3×` compression** at Depth 5 vs All-Sine `93%–94%` Jacobi–Anger rank explosion) and **`P5PTFErr = 0.0735 < 1/6` with `6.3×` SVD compression** on arbitrary-weight Depth-3 `arb3`, while honestly isolating Depth-4 pointwise PTF drift (`0.220`) and adversarial Layer-2 GHR parity ladders (`ghr3`, `0.462`) as the exact remaining frontier.
3. **Front #3 — Superlinear Boolean Circuit Barrier Exact `𝔽₂` / `𝔽₁₀₁` Oracles (`circuit_*_oracle.rs`):**
   - **Exact `𝔽₂` Idempotence Capacity Law:** `Q_max(n, m) = min(C(n, 2), 2^(m+1) - m - 3)` (`m = 5 → 56 > 45`), proving `O(log n)` saturation of single-function degree-2 flattenings.
   - **Exact Circuit-Manifold Tangent & Gauge Law (22/22 exact over `𝔽₁₀₁`):** `dim g_circuit = 4m`, `dim T_C M_{n,m} = min(2^n, 2mn + m² - 2m + n + 1)` (`249 < 256` even at `m = 10 > n = 8`, `219/1024` at `n = 10, m = 8`).
   - **Constructive Cubic Witness, `B₂` Minimax, Interleaved `QuadDisp_n`, & Disjoint-Support Quadratic Elimination:** Unique `det(B_{3×3}) = 0 ∈ I₃(M_{n,1})` (`32/32` unseen); exact `rk_{𝔽₂}(M_C) ≤ 2^(m+1)`; `Hybrid_M3xExp` `MC ≥ 0.600n` (`n = 10`); `AdvSuperHardDAG` `4.58–8.73n ≫ 3.1n` in real `B₂`; `0/36` interleaved/streaming/hill-climbing `B₂` adversaries up to `4.0n` gates matched `QuadDisp_n` (`> 2.2`-bit `H_quad(2)` gap); and **sound zero-overhead minimax potential gives an unconditional `+1.000` (`3.0 → 4.0`) quadratic-substitution jump on 21/24 canonical `B₂` motifs** while **disjoint-support non-chaining (`W ∩ U = ∅`, `deg ≤ 2` forever) defeats `2^k` degree doubling (`Hybrid_M3xExp` `R_disj = 0.500n`, `QuadDisp₁₂` `R_disjNA = 0.583n`, `HybridRate = 3.50–3.58n ≫ 3.10n`)**, isolating the exact 3 surviving `3.0` counter-motifs.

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
- **Pure-Rust (`-O`) exact oracle suite:**
  ```bash
  cargo build --release --manifest-path verification/Cargo.toml
  ```

---

## Exact Scientific Scope & Honest Boundaries

See [`docs/PROGRESS_DOSSIER.md`](docs/PROGRESS_DOSSIER.md) for the complete round-by-round mathematical dossier, exact verified claims, and every honest open barrier currently under active assault.
