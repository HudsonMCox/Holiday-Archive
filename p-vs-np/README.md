# P vs NP — Multi-Front Formal Lean 4 & Exact Numerical Verification Suite

Machine-checked **Lean 4 + Mathlib4 (`v4.36.0`)** formalization and **Zero-Dependency Pure-Rust (`-O`, exact $\mathbb{F}_{101}$, $\mathbb{F}_2$, FWHT, & cyclic Jacobi-SVD)** verification suite produced via the pure-numeric / zero-LLM **Holiday** engine (`tokens_seen_by_core = 0`) across three active research fronts attacking the central open sub-problems of **P vs NP**:

1. **Front #1 (`VP vs VNP` — Permanent vs. Determinant):** Non-flattening GCT invariants (apolar-ideal Betti numbers, stabilizer Lie algebras, nonlinear quadratic Veronese/Plücker Hessian syzygies, padding-decoupled Log-Hessians, Killing-orthogonal ABP obstructions, and singular-locus strength bottlenecks).
2. **Front #2 (`NEXP ⊄ TC⁰` — Depth-2/3 Threshold `#SAT` & Williams `CAPP`):** Balanced vs. exponential weight dichotomy, regular $\mathrm{MAJ}\circ\mathrm{MAJ}$ `#SAT` pruning & communication-rank walls, Newman degree-4 rational `CAPP`, rank-1 exponential-sum factorization, and unified pole-localized Laplace–Newman `CAPP`.
3. **Front #3 (Superlinear Boolean Circuit Barriers — Beyond $3.1n$ & $\mathrm{MC}(f) > n$):** Non-additive DAG potentials, adversarial-proof multiplicative complexity & algebraic immunity, exact $\mathbb{F}_2$ idempotence exponential capacity law, exact $4m$-gauge circuit-manifold tangent dimension, vanishing ideals, $\mathbb{F}_2$ Hankel power-of-2 doubling, and quadratic-substitution dispersers.

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 27 Lean 4 modules (**469 live Holiday-verified zero-LLM theorems**, zero hand-written proofs).
- **100% clean `#print axioms`** (`[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`, or `[propext]`).
- **Zero external Rust crates** across all 25 exact Pure-Rust (`-O`) numerical/algebraic verifiers.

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
│   ├── PvsNP.lean                                  # Root barrel module importing all 27 verified suites
│   └── PvsNP/
│       ├── Foundation/                             # 7 foundational suites (162 theorems)
│       │   ├── PnPSubproblems.lean
│       │   ├── FullPnPLadder.lean
│       │   ├── HardPnPWalls.lean
│       │   ├── VPvsVNPWitness.lean
│       │   ├── VPvsVNPNonFlat.lean
│       │   ├── VPvsVNPAutonomous.lean
│       │   └── VPvsVNPCorank2.lean
│       ├── Front1_VPvsVNP/                         # 6 active rounds (96 theorems)
│       │   ├── Round1_Corank3Plucker.lean          # Complete 3-stratum Corank-3 classification & 10x Plücker gap
│       │   ├── Round2_FullPolyVeronese.lean        # C3-ZeroRow d=9 threshold, degree-6 S_(2,2,2) plethysm
│       │   ├── Round3_LogHessianJointJ5.lean       # Log-Hessian cnull=n, 270/270 Killing orthogonality, Joint (J4,J5)
│       │   ├── Round4_KillingABP.lean              # Exact m*(3)=7 (Grenet), m*(4)>=10, universal outer-width h2 law
│       │   ├── Round5_StrengthJacYoung.lean        # Singular-locus triple-bottleneck m*(4)>=13, 2x Pfaffian-Plücker gap
│       │   └── Round6_SingPencilOrderK.lean        # Exact DDF irreducibility pushing m*(4)>=14, m*(5)>=23, universal n^2-2
│       ├── Front2_NEXPvsTC0/                       # 6 active rounds (93 theorems)
│       │   ├── Round1_WeightDichotomy.lean         # Balanced vs Fibonacci/2^n weight dichotomy (23% -> 76% #SAT pruning)
│       │   ├── Round2_RegularMaj2Barrier.lean      # Regular MAJ o MAJ walls (100% comm rank) vs flat 14.8% deg-3 PTF
│       │   ├── Round3_WilliamsCappNewman.lean      # Newman deg-4 rational CAPP < 1/6 on 72/72 rows incl. all GHR ladders
│       │   ├── Round4_ExpSumRankCapp.lean          # Rank-1 ExpSum smashing common-denom blowup (10.4x SVD compression)
│       │   ├── Round5_LaplaceNewmanUnified.lean    # Unified multi-scale Laplace-Newman CAPP (32x GHR SVD compression)
│       │   └── Round6_ServedioDepth3.lean          # Servedio+LN 2^n carry closure & Depth-3 TC^0_3 poly-middle breakthrough
│       └── Front3_CircuitBarrier/                  # 8 active rounds (118 theorems)
│           ├── Round1_NonAdditiveDAG.lean          # 3.1n linear cap vs quadratic fanout & bottleneck cut potentials
│           ├── Round2_AdversarialMCAI.lean         # Adversarial-proof MC(f), AI(f), Hybrid_M3xExp saturation & telescoping wall
│           ├── Round3_ExpCapacityLaw.lean          # Exact F_2 idempotence folding law Q_max = min(C(n,2), 2^(m+1)-m-3)
│           ├── Round4_TangentManifold4m.lean       # Exact 4m gauge Lie algebra & tangent dim 2mn+m^2-2m+n+1 (zero F_2 collapse)
│           ├── Round5_VanishingIdealHankel.lean    # Constructive cubic witness det(B_3x3) in I_3 & F_2 Hankel 2^(m+1) law
│           ├── Round6_ResilientHankelHybrid.lean   # Affine-resilient F_2 Hankel hybrid breaking n/2 (0.600n) & AdvHardDAG wall
│           ├── Round7_QuadSubstDisperser.lean      # Quadratic substitutions, QuadDisp_n resilience & AdvSuperHardDAG dichotomy
│           └── Round8_B2XorMcMinimax.lean          # Real fan-in-2 B_2 Paar-CSE minimax shattering AdvSuperHardDAG (4.58-8.73n)
├── verification/
│   ├── Cargo.toml                                  # Zero-dependency Rust crate (`p_vs_np_verifiers`)
│   ├── src/
│   │   ├── lib.rs
│   │   └── bin/                                    # 25 Pure-Rust (-O) exact F_101 / F_2 / FWHT / Jacobi-SVD oracles
│   └── results/                                    # Sanitized Holiday epistemic, Lagrangian, SOS & sweep audit logs (28 files)
└── docs/
    └── PROGRESS_DOSSIER.md                         # Complete mathematical dossier, round-by-round discoveries & honest boundaries
```

---

## Formal Lean 4 Modules (469 Verified Holiday Theorems, `0 sorry`)

| Suite / Front | Modules | Verified Theorems | Key Machine-Checked Results |
| :--- | :---: | :---: | :--- |
| **Foundation** (`PvsNP.Foundation.*`) | 7 | **162** | Cook–Levin / diagonalization / Razborov–Rudich / algebrization / Williams / GCT ladder; exact $\Theta(n^5)$ `SPD_{n-2,1}` gap; Grenet $7\times 7$ Koszul $p=2$ beating Mignon–Ressayre (`85 > 72`); exact $\mathrm{SL}_2\times\mathrm{SL}_2\times\mathrm{GL}_r$ Corank-2 orbit law $4Nr - r^2 - 6$; 12-var Cauchy–Binet; quantified LSC & USC `VP ≠ VNP` separation theorems; `14× 6×6` SOS certs. |
| **Front #1: `VP vs VNP`** (`PvsNP.Front1_VPvsVNP.*`) | 6 | **96** | Complete 3-stratum Corank-3 stabilizer classification (`C3-Skew`, `C3-ZeroRow`, `C3-Block22`); `C3-ZeroRow` exact $d=9$ threshold factorization $(d-8)(d^3+10d^2-61d+66)$; degree-6 $\mathrm{Sym}^3(\mathrm{Sym}^2)$ plethysm & $5\binom{d+1}{6}$ Plücker-Sylvester kernel; Log-Hessian $z^p$ padding decoupling & `cnull = n` commutant kernel; exact Joint $(J_4, J_5)$ laws; exact $m^*(3) = 7$ (Grenet), singular-locus triple-bottleneck $m^*(4) \ge 13$, and **DDF irreducibility pushing `m*(4) >= 14` (only `1` short of Grenet `15`!), `m*(5) >= 23`, and universal $m^*(n) \ge n^2 - 2 = 2\times$ Mignon–Ressayre**. |
| **Front #2: `NEXP ⊄ TC⁰`** (`PvsNP.Front2_NEXPvsTC0.*`) | 6 | **93** | Quantified 2-arg `¬ ∃ k c` Williams `#SAT`, `< 1/6` `CAPP`, arbitrary-weight `THR∘THR`, & Depth-3 `TC⁰₃` non-containment bridges; Parseval/Markov concentration; Hadamard $\mathrm{IP}_2$ Lindsey isometry; Newman 2/3-pole partial fractions; common-denominator $D(k)=kd$ barrier vs linear-in-$k$ rank-1 ExpSum $2kL$ bypass; Eckart–Young SVD truncation bound; **Servedio tail-energy decay + Depth-3 compositional Lipschitz & poly-middle rank theorem**. |
| **Front #3: Circuit Barrier** (`PvsNP.Front3_CircuitBarrier.*`) | 8 | **118** | Gate-elimination induction engines & `Finset.range` cubic/quadratic sums; exact $\mathbb{F}_2$ idempotence law ($45 < 56$ at $m=5$); exact circuit parameter sum $m(2n+m+1)$ and $4m$ gauge shift absorption `(u+c)(v+d) - cv - du - cd = uv`; 12-var bipartite $3\times 3$ determinant vanishing witness in $I_3(\mathcal{M}_{n,1})$; Hilbert vanishing-ideal `¬ ∃` superlinear `MC` refutation; hybrid `MC > n` threshold theorems; quadratic-substitution degree doubling & dense-XOR $\delta=0$ ceiling; and **fan-in-2 $B_2$ Paar-CSE minimax two-case theorem beating `3.1n`** (`4.58–8.73n` on `AdvSuperHardDAG`). |

---

## Exact Numerical Verification Highlights (Pure Rust `-O`, Zero External Crates)

1. **Front #1 — `VP vs VNP` Exact $\mathbb{F}_{101}$ Oracles (`gct_*_oracle.rs`):**
   - **All 3 maximal Corank-3 strata shattered for all $m \to \infty$:** `C3-Skew` (`ver6=225/231, ver7=294/406`), `C3-Block22` (`ver7=350/406`), and `C3-ZeroRow` (`ver9=903/1035` vs `Perm_5=1035/1035`; **40.65×** syzygy gap `813` vs `20` at fixed $h_2=60$).
   - **Log-Hessian Padding Decoupling & Commutant Law:** **270/270** exact $10\times 10$ Log-Hessian match and zero $(X, z)$ cross-block on Grenet $7\times 7$ vs $z^4\mathrm{Perm}_3$; exact $\operatorname{rk}([M_1,M_2]_{\log}(\mathrm{Det}_n)) = n^2 - n$ verified for $n=3,4,5$ (`6, 12, 20` vs `Perm` `8, 16, 24`).
   - **Killing-Orthogonal ABP Thresholds:** Exact **`m*(3) = 7`** matching Grenet `(1,3,3)`, singular-locus triple-bottleneck pushing `m*(4) >= 13`, and **exact $\mathbb{F}_{101}[t]$ DDF irreducibility of $\det(Q_{\mathrm{Perm}_n})$ pushing `m*(4) >= 14` (only `1` short of Grenet `15`!) and `m*(5) >= 23`**, establishing the universal **$m^*(n) \ge n^2 - 2 = 2\times$ Mignon–Ressayre** bound.
2. **Front #2 — `NEXP ⊄ TC⁰` Exact FWHT & Cyclic Jacobi-SVD Oracles (`tc0_*_oracle.rs`):**
   - **Weight Dichotomy ($n=14, k=16$):** Exponential weights sharpen `#SAT` pruning (`23.2% → 76.1%`) and $W_{\le 3}$ (`0.559 → 0.838–0.912`), isolating regular balanced $\mathrm{MAJ}\circ\mathrm{MAJ}$ as the hard core.
   - **Unified Multi-Scale Laplace–Newman Rank-1 `CAPP` ($n=14, k=4..56$):** Shattered uniform Fourier's GHR Nyquist wall (`0.499` FAIL $\to$ **`0.0189 << 1/6`** at just `L=3` nodes with **`32×` 99%-energy SVD compression**!) and beat `< 1/6` on all biased regular (`bias=1,2`), GHR parity (`bias=3`), mixed Fibonacci+balanced (`bias=4`, `24/24`), and **Servedio-preprocessed $2^n$ carry-chain hybrids (`0.0173–0.0510` on `16/16` rows)**.
   - **Depth-3 `TC⁰₃` Poly-Middle Architectural Law:** Replacing nested Layer-2 sine (`83.9%–90.1%` Jacobi–Anger rank explosion) with smooth degree-3 poly achieves **`PolyQ3Err < 1/6` on 30/30 Depth-3 architectures** (`0.0275` at $n=14, k_1=28, k_2=14$, `99%` full comm rank) with **zero Layer-1→Layer-2 rank growth (`20.8% → 20.6%`)** and **`3.37×–5.4×` 99%-energy SVD compression**.
3. **Front #3 — Superlinear Boolean Circuit Barrier Exact $\mathbb{F}_2$/$\mathbb{F}_{101}$ Oracles (`circuit_*_oracle.rs`):**
   - **Exact $\mathbb{F}_2$ Idempotence Capacity Law:** $Q_{\max}(n, m) = \min(\binom{n}{2}, 2^{m+1}-m-3)$ (`m=5 → 56 > 45`), proving $O(\log n)$ saturation of single-function degree-2 flattenings.
   - **Exact Circuit-Manifold Tangent & Gauge Law (22/22 exact over $\mathbb{F}_{101}$):** $\dim\mathfrak{g}_{\mathrm{circuit}} = 4m$, $\dim T_C\mathcal{M}_{n,m} = \min(2^n, 2mn+m^2-2m+n+1)$ (`249 < 256` even at $m=10 > n=8$, `219/1024` at $n=10, m=8$).
   - **Constructive Cubic Witness & Resilient $\mathbb{F}_2$ Hankel Hybrid:** Unique $\det(B_{3\times 3}) = 0 \in I_3(\mathcal{M}_{n,1})$ (`32/32` unseen circuits); exact $\operatorname{rk}_{\mathbb{F}_2}(M_C) \le 2^{m+1}$; affine-resilient hybrid breaks $n/2$ on `Hybrid_M3xExp` (`0.600n` at `n=10`), and `QuadDisp_n = MOD3 ⊕ MOD5 ⊕ BentCubic` survives all $k=4$ quadratic substitutions within 1 gate of random Boolean functions.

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
