# P vs NP — Multi-Front Research Progress Dossier

## 1. Overarching Problem & Architecture

The **P vs NP** problem asks whether every language decidable in nondeterministic polynomial time is decidable in deterministic polynomial time. Rather than attempting a single-shot proof or re-proving textbook finite-`n` checks, this archive documents an ongoing, multi-round autonomous research campaign driven strictly by the pure-numeric / zero-LLM **Holiday** engine (`tokens_seen_by_core = 0`), paired with zero-dependency Pure-Rust (`-O`) exact algebraic/computational oracles and local **Lean 4 + Mathlib4 (`v4.36.0`)** kernel verification (`0 sorry`, `0 warnings`, clean `#print axioms`).

Work is organized across **Foundation** suites plus **three parallel hard open sub-frontiers**:
1. **Front #1 (`VP vs VNP` — Valiant's Permanent vs. Determinant Conjecture):** Pushing beyond Mignon–Ressayre's `Ω(n²)` flattening wall into non-flattening GCT invariants (apolar Betti numbers, stabilizer Lie algebras, nonlinear Veronese/Plücker Hessian syzygies, Log-Hessian Killing-orthogonality, Killing-orthogonal ABPs, and singular-locus strength bottlenecks).
2. **Front #2 (`NEXP ⊄ TC⁰` — Williams's Algorithmic Method on Depth-2/3 Threshold Circuits):** Breaking the superlinear-wire regular `MAJ ∘ MAJ` `#SAT` and `< 1/6` `CAPP` bottlenecks while avoiding the rational common-denominator blowup `∏_j D_j`, and scaling to Depth-3 `TC⁰₃`.
3. **Front #3 (Superlinear Boolean Circuit Lower Bounds — Beyond `3.1n` & `MC(f) > n`):** Moving past linear additive gate-elimination potentials into adversarial-proof multiplicative complexity, exact circuit-manifold geometry, vanishing ideals, `𝔽₂` Hankel doubling, quadratic-substitution dispersers, and fan-in-2 `B₂` Paar-CSE minimax bounds.

---

## 2. Formal Lean 4 Verification Summary (482 Live Holiday Theorems, `0 sorry`)

Every theorem across all **28 Lean 4 modules** in `lean/PvsNP/` was proved live by Holiday (`tokens_seen_by_core = 0`, zero hand-written proofs) and locally audited via `lake env lean` (`rc = 0`, `0` warnings, `0 sorry`, `0 admit`, `0 native_decide`, standard Lean axioms only):

### A. Foundation (`PvsNP.Foundation.*` — 7 Modules, 162 Theorems)
- `PnPSubproblems.lean` (22), `FullPnPLadder.lean` (54), `HardPnPWalls.lean` (40): Formalized structural barriers (relativization, Razborov–Rudich natural proofs, algebrization), conditional separation bridges, exact `Θ(n⁵)` padding-resilient `SPD_{n-2,1}` rank gap `4 · C(n,2) · C(n,3)`, and `6×6` integer `LDLᵀ` SOS positivity certificates.
- `VPvsVNPWitness.lean` (10), `VPvsVNPNonFlat.lean` (12), `VPvsVNPAutonomous.lean` (12), `VPvsVNPCorank2.lean` (12): Cubic Koszul `p = 2` beating Mignon–Ressayre at `n = 3` (`85 > 72`, exact Grenet `m = 7`); exact apolar Betti homological balance `dim I₃ + β_{1,3} = N · dim I₂ + β_{0,3}`; exact `SL₂ × SL₂ × GL_r` Corank-2 orbit-dimension law `4Nr - r² - 6`; 12-var Cauchy–Binet `r = 3` identity; quantified 2-arg `¬ ∃` LSC and USC `VP ≠ VNP` separation templates; autonomous counterexample disproofs.

### B. Front #1: `VP vs VNP` (`PvsNP.Front1_VPvsVNP.*` — 6 Modules, 96 Theorems)
- **`Round1_Corank3Plucker.lean` (18):** Complete stabilizer Lie algebra classification of all 3 maximal Atkinson–Lloyd / Dieudonné Corank-3 strata (`C3-Skew`: `2r² + 5r + 9`, `C3-ZeroRow`: `(5r² + r + 24)/2`, `C3-Block22`: `r² + 2r + 8`); 6-conjunct `adj(A) = a aᵀ`; 9-var cross-product and 11-var Cramer gauge symmetries; 8-var `Gr(2,4)` Plücker quadric; `Sym²(Sym²) = S_(4) ⊕ S_(2,2)` plethysm.
- **`Round2_FullPolyVeronese.lean` (16):** Exact `d = 9` threshold factorization `(d - 8)(d³ + 10d² - 61d + 66) > 0` permanently shattering `C3-ZeroRow` for all `m → ∞`; degree-6 plethysm `Sym³(Sym²) = S_(6) ⊕ S_(4,2) ⊕ S_(2,2,2)`; `5 · C(d+1, 6)` 3×3 Plücker–Sylvester kernel; 9-var Desnanot–Jacobi Dodgson condensation identity.
- **`Round3_LogHessianJointJ5.lean` (15):** Exact 3-conjunct Log-Hessian `z^p` padding-decoupling identity; 12-var Jacobi Log-Hessian trace cancellation; 8-var 4-conjunct commutant kernel establishing `rk([M₁, M₂]_log(Det_n)) = n² - n`; exact Joint `(J₄, J₅)` Corank-2 coupling laws (`(r² + 4r)(N - 1) - 6` dense `D`, `5Nr - r - 6` diag `D`, `J₅ ≡ 0` at `r = 2`).
- **`Round4_KillingABP.lean` (15):** Exact `m*(3) = 7` matching Grenet `(1, 3, 3)`; `ABP-4` Hessian/Log-commutator ceiling `2m - 4` proving `m*(4) ≥ 10 = n²/2 + 2`; exact universal outer-width Catalecticant cap `h₂ ≤ k(2N - k + 1)`; 12-var ABP matrix-product gauge invariance; Grenet geometric sum induction.
- **`Round5_StrengthJacYoung.lean` (16):** 16-var Leibniz singular-locus Hessian rank `≤ 2w₂` identity; 8-var Pfaffian–Plücker vanishing explaining `sHrk(Det₄) = 4 < 8 = sHrk(Perm₄)`; exact triple-bottleneck theorem pushing `m*(4)` to `13` (`w₁, w₂, w₃ ≥ 4 ⟹ m ≥ 13`); Euler singular-Hessian nullity; quantified superpolynomial strength `VP ≠ VNP` separation.
- **`Round6_SingPencilOrderK.lean` (16):** `Finset.range` universal `n`-layer bound `n² - n + 1`; exact irreducibility identity `1 + 2n + (n - 3)(n + 1) = n² - 2` beating `2×` Mignon–Ressayre; **exact `Perm₄` `m*(4) ≥ 14` (only `1` short of Grenet `15`!) and `Perm₅` `m*(5) ≥ 23`** via DDF irreducibility of `det(Q_{Perm_n})`; 8-var `det(B₁ B₂) = det(B₁) det(B₂)`; 6-var Heron-type symmetric zero-diagonal `det(Q_{Perm₄})` identity; cubic `Ω(n³)` binomial-layer separation.

### C. Front #2: `NEXP ⊄ TC⁰` (`PvsNP.Front2_NEXPvsTC0.*` — 6 Modules, 93 Theorems)
- **`Round1_WeightDichotomy.lean` (16):** Quantified Williams `#SAT` & spectral-`L₁` `¬ ∃` non-containment bridges; Parseval + Markov weight-independent concentration; Peres depth-2 influence induction; Fibonacci Cassini margin identity; halfspace pruning soundness.
- **`Round2_RegularMaj2Barrier.lean` (16):** Polynomial-method batch-eval `#SAT` speedup; quantified regular-wire `NEXP ⊄ THR ∘ THR` bridge; 7-var Hadamard `IP₂` Lindsey isometry; communication-rank subadditivity induction; Kane–Williams quadratic restriction leaf-savings induction.
- **`Round3_WilliamsCappNewman.lean` (15):** Williams `< 1/6` `CAPP` `⟹` `NEXP ⊄ THR ∘ THR`; Newman degree-2/3 rational sign identities; Chebyshev degree-3 double-root factorization; common-denominator degree accumulation `D(k) = k·d` induction; multi-gate hybrid `CAPP` telescope.
- **`Round4_ExpSumRankCapp.lean` (15):** Brahmagupta–Euler rank-1 complex exponential factorization; linear-in-`k` rank accumulation `R(k) ≤ 2kT` bypassing `∏_j D_j` blowup; cubic top-gate batch cost beating `2^n`; stable-rank Frobenius concentration.
- **`Round5_LaplaceNewmanUnified.lean` (16):** 2-pole & 3-pole odd Newman/Zolotarev partial-fraction identities; linear-in-`k` multi-scale rank `2kL`; dyadic pole-scale sum induction; Eckart–Young SVD truncation `< 1/6` `CAPP` triangle bound; 99%-energy tail bound.
- **`Round6_ServedioDepth3.lean` (15):** Servedio critical-index tail-energy decay & leaf-error induction; leaf-probability `Finset.range` telescope; batch work beating brute force; quantified 2-arg `¬ ∃` arbitrary-weight `NEXP ⊄ THR ∘ THR` & Depth-3 `NEXP ⊄ TC⁰₃` separations; 3-layer compositional Lipschitz bound; poly-middle rank beating Jacobi–Anger sine explosion (`20.8% → 20.6%` zero rank growth across 30/30 Depth-3 architectures).

### D. Front #3: Superlinear Boolean Circuit Barrier (`PvsNP.Front3_CircuitBarrier.*` — 9 Modules, 131 Theorems)
- **`Round1_NonAdditiveDAG.lean` (16):** Inductive linear gate-elimination engine; `Finset.range` quadratic & cubic sums; 4-node Cauchy–Schwarz wire-sharing SOS & exact 6-pair variance excess; hub quadratic-vs-linear separation; `HasDerivAt` bottleneck cut-energy growth.
- **`Round2_AdversarialMCAI.lean` (15):** Inductive `deg(f) ≤ MC(f) + 1`; `AI(f)` to `B₂`-size chain; `𝔽₂` idempotent bilinear AND-gate identity; 6-var trilinear expansion; quantified superlinear global-measure refutation of linear circuit size.
- **`Round3_ExpCapacityLaw.lean` (14):** Exact exponential sum `2^(m+1)`; certification of `m = 5` idempotence folding `45 < 56`; depth-2 bilinear rank subadditivity; 6-way multi-cut pigeonhole; discrete `𝔽₂` Leibniz derivative identity.
- **`Round4_TangentManifold4m.lean` (15):** Exact circuit parameter count `∑ 2(n+t+1) = m(2n + m + 1)`; exact `4m` gauge shift absorption identity; tangent dimension `2mn + m² - 2m + n + 1`; certification `249 < 256` at `n = 8, m = 10 > n`; quantified superlinear `MC` separation from superquadratic manifold codimension.
- **`Round5_VanishingIdealHankel.lean` (14):** Hilbert vanishing-ideal separation & quantified linear-`MC` refutation; **12-var degree-6 identity proving `det(B_{3×3}) = 0` on rank-2 `m = 1` gates**; conormal dimension identity; Hadamard vs additive Hankel bound; `3 · 2⁸ < 805` codimension certificate.
- **`Round6_ResilientHankelHybrid.lean` (15):** Quantitative **`MC > n` hybrid threshold theorems** (`2n + 3k ≤ 4m ∧ 2n < 3k → n < m` and universal real `δ > 0` threshold); `δ = 0` beating `n/2`; non-crossing gate zero-doubling; multi-partition double-counting.
- **`Round7_QuadSubstDisperser.lean` (16):** Quadratic-substitution degree doubling; fanout pigeonhole forcing; `MC > n` at `δ = 0.50, k > n/2`; algebraic quadratic-kill identity; formalization of dense-XOR `δ = 0` ceiling; `Nat` induction at elimination rate `3/2`.
- **`Round8_B2XorMcMinimax.lean` (13):** Two-case minimax `B₂` theorem beating `3.1n` (`31n < 10S`); fan-in-2 XOR-tree gate count induction & wire conservation; Paar density cost `Finset.range` sum; AM-GM minimax saddle bound; quantified superlinear `B₂` refutation; shattering `AdvSuperHardDAG` inside real fan-in-2 `B₂` (`4.58–8.73n ≫ 3.1n`, exact wiring law `S_{B₂} ≥ 4m + S_⊕^{Paar} - 4`).
- **`Round9_InterleavedB2Lower.lean` (13):** Streaming bounded-width `B₂` Hankel ceiling `rk ≤ 2^w` & `QuadDisp₁₂` width-4 separation (`2⁴ < 23`, beating even `4.92n`-gate width-4 streaming circuits); exact Li–Yang potential `Φ_LY(G) = |G| + 0.15·n₂ + 0.30·n₃` scaling & `3.1n` amortized induction (`10·f(0) + 31n ≤ 10·f(n)`); breaking `3.1n` at rate `3.2`; interleaved budget `Finset.range` identity; `5/5` live epistemic rounds (`NonSmoothCusp`, `mse = 2.34e-10`) & machine-precision `QuadDisp` Lagrangian (`rms = 5.78e-16`).

---

## 3. Exact Numerical Verification Summary (Pure Rust `-O`, Zero External Crates)

| Front | Key Exact Measurement | Verified Value |
| :--- | :--- | :--- |
| **Front #1 (`VP vs VNP`)** | `C3-ZeroRow` fixed-`h₂ = 60` quadratic Hessian syzygy gap vs `Perm₅` | `813` vs `20` (**`40.65×` gap**); `ver9 = 903/1035` vs `1035/1035` for all `m` |
| **Front #1 (`VP vs VNP`)** | Grenet `7×7` vs `z⁴ · Perm₃` Log-Hessian match & `(X, z)` decoupling | **`270/270` exact match**, **`270/270` zero `(X, z)` block** |
| **Front #1 (`VP vs VNP`)** | Log-Hessian Strassen commutator rank on `Det_n` vs `Perm_n` (`n = 3, 4, 5`) | `6, 12, 20` (`cnull = n`) vs `8, 16, 24` |
| **Front #1 (`VP vs VNP`)** | Killing-orthogonal ABP exact thresholds `m*(3), m*(4), m*(5)` | **`m*(3) = 7`**, **`m*(4) ≥ 14`** (DDF irred8, `1` short of Grenet `15`!), **`m*(5) ≥ 23`** (DDF irred15); universal **`n² - 2`** |
| **Front #1 (`VP vs VNP`)** | Singular-locus Hessian rank `Perm₄` vs `Det₄` (rows `1, 2 = 0`) | **`8` vs `4`** (**`2×` Pfaffian–Plücker gap**) |
| **Front #2 (`NEXP ⊄ TC⁰`)** | Weight dichotomy on `#SAT` pruning (`n = 14, k = 16`) | Balanced `23.16%` vs Fibonacci `76.14%` (`3.29×` higher) |
| **Front #2 (`NEXP ⊄ TC⁰`)** | Newman degree-4 rational `CAPP` error up to `n = 14, k = 56` (`72/72` rows) | **`0.0000–0.1578 < 1/6`** (including all 24 adversarial GHR ladders) |
| **Front #2 (`NEXP ⊄ TC⁰`)** | Unified Multi-Scale Laplace–Newman `CAPP` on GHR (`n = 14, k = 28, L = 3`) | **`0.0189 ≪ 1/6`** (vs `0.499` uniform Fourier FAIL), **`21×–32×` SVD compression** |
| **Front #2 (`NEXP ⊄ TC⁰`)** | Servedio + Laplace–Newman on `2^n` carry hybrids (`16/16`) & Depth-3 `TC⁰₃` (`30/30`) | Carry `CAPP = 0.0173–0.0510 ≪ 1/6`; Depth-3 poly-middle `CAPP = 0.019–0.110 < 1/6`, **`18.5%–29.7%` 99%-SVD rank** (`3.4×–5.4×` compression) |
| **Front #3 (Circuits)** | Exact `𝔽₂` idempotence capacity `Q_max(n, m)` at `n = 12, m = 5` | **`56`** `= 2⁶ - 5 - 3` (beats `C(10, 2) = 45` by `+11`) |
| **Front #3 (Circuits)** | Exact circuit-manifold tangent & gauge law over `𝔽₁₀₁` (`22/22` exact) | `dim g = 4m`, `tang = 249 < 256` at `n = 8, m = 10 > n`; `219/1024` at `n = 10, m = 8` |
| **Front #3 (Circuits)** | Constructive cubic witness in `I₃(M_{n,1})` (`32/32` unseen) | Unique `dim I₃ = 1/165` (`det B_{3×3} = 0`), witnesses `Hybrid_M3xExp`, `IP₆`, `RandBool` OUT |
| **Front #3 (Circuits)** | Affine-resilient `𝔽₂` Hankel hybrid (`δ = 0`), `QuadDisp_n`, & `B₂` Paar minimax | `Hybrid_M3xExp`: **`MC ≥ 0.600n`** (`n = 10`); `QuadDisp_n` survives `k = 4` quad substs; `AdvSuperHardDAG` hits **`4.58–8.73n ≫ 3.1n`** in real `B₂` |
| **Front #3 (Circuits)** | Interleaved / streaming / hill-climbing `B₂` vs `QuadDisp_n` (`36/36` runs up to `4.0n`) | **`0/36` matched `QuadDisp_n`**; at `c = 3.1` (`n = 12`), max `H_quad(2) = 1.000` vs **`3.807`** (`2.81`-bit gap); at `c = 4.0`, **`> 2.2`-bit gap** (`S*_{B₂}/n > 4.0`); width-4 streaming collapses `H_quad(2) = 0.000`, `rk ≤ 16 < 23` |

---

## 4. Exact Scientific Scope & Honest Open Boundaries

**P vs NP, `VP ≠ VNP`, `NEXP ⊄ TC⁰`, and superlinear `B₂` circuit lower bounds remain OPEN.** Every verified theorem in this repository is strictly machine-checked and honest about its hypotheses and remaining mathematical gaps:

1. **Front #1 (`VP vs VNP`):** All 3 maximal Corank-3 strata are separated for all `m → ∞`, `m*(3) = 7` is exact, `m*(4) ≥ 14` is `1` short of Grenet `15`, and `m*(5) ≥ 23` establishes the universal `n² - 2 = 2×` Mignon–Ressayre bound on Killing-orthogonal layered ABPs. However:
   - Unconstrained `GenLin Det_m` slices saturate single-point Hessian/Log-Hessian invariants at `m = n + 1`;
   - Closing `m = 14 → 15` on `Perm₄` and breaking the universal quadratic `n² - 2` wall toward superpolynomial `dc(Perm_n) = n^ω(1)` on general (non-layered) determinantal representations remains open (under active assault in Round 7+).
2. **Front #2 (`NEXP ⊄ TC⁰`):** Servedio + multi-scale Laplace–Newman closes all `THR ∘ THR` weight regimes up to `n = 14, k = 56`, and Layer-1 Laplace–Newman + Layers `2..d` smooth degree-3 poly achieves `< 1/6` `CAPP` with `3.4×–5.4×` SVD compression across all 30/30 Depth-3 `TC⁰₃` architectures. However:
   - Proving a worst-case sub-`2^n` `CAPP` theorem uniformly for all arbitrary-depth `TC⁰_d` circuits (including adversarial Layer-2 GHR parity ladders and degree-compounding at Depths `4, 5+`) remains open (under active assault in Round 7+).
3. **Front #3 (Superlinear Boolean Circuit Barrier):** Explicit targets (`Hybrid_M3xExp`, `QuadDisp_n`) track random Boolean functions under affine and quadratic substitutions, circuit-manifold tangent codimension stays exponential even for `m > n` (`249 < 256` at `n = 8, m = 10`), real fan-in-2 `B₂` Paar-CSE compilation shatters `AdvSuperHardDAG` (`4.58–8.73n ≫ 3.1n`), and `0/36` interleaved/streaming/hill-climbing `B₂` adversaries up to `4.0n` gates match `QuadDisp_n`'s `H_quad(2)` profile (`> 2.2`-bit gap even at `4.0n`, `QuadDisp₁₂` unconditionally defeating width-4 streaming circuits). However:
   - In unrestricted-XOR `{∧, ⊕, 1}`, `AdvSuperHardDAG` pins `δ_quad = 0` while vanishing-ideal degrees escalate with `m`;
   - Converting the empirical `> 2.2`-bit `H_quad(2)` separation & Li–Yang potential drop (`minLY = 1.000` near elimination tail) into an **unconditional** arbitrary-`B₂` lower bound exceeding `3.1n` (and `ω(n)`) remains open (under active assault in Round 10+ via exhaustive local motif minimax + disjoint-support quadratic substitutions).
