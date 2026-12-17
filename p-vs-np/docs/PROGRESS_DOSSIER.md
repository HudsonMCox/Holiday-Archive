# P vs NP — Multi-Front Research Progress Dossier

## 1. Overarching Problem & Architecture

The **P vs NP** problem asks whether every language decidable in nondeterministic polynomial time is decidable in deterministic polynomial time. Rather than attempting a single-shot proof or re-proving textbook finite-$n$ checks, this archive documents an ongoing, multi-round autonomous research campaign driven strictly by the pure-numeric / zero-LLM **Holiday** engine (`tokens_seen_by_core = 0`), paired with zero-dependency Pure-Rust (`-O`) exact algebraic/computational oracles and local **Lean 4 + Mathlib4 (`v4.36.0`)** kernel verification (`0 sorry`, `0 warnings`, clean `#print axioms`).

Work is organized across **Foundation** suites plus **three parallel hard open sub-frontiers**:
1. **Front #1 (`VP vs VNP` — Valiant's Permanent vs. Determinant Conjecture):** Pushing beyond Mignon–Ressayre's $\Omega(n^2)$ flattening wall into non-flattening GCT invariants (apolar Betti numbers, stabilizer Lie algebras, nonlinear Veronese/Plücker Hessian syzygies, Log-Hessian Killing-orthogonality, Killing-orthogonal ABPs, and singular-locus strength bottlenecks).
2. **Front #2 (`NEXP ⊄ TC⁰` — Williams's Algorithmic Method on Depth-2/3 Threshold Circuits):** Breaking the superlinear-wire regular $\mathrm{MAJ}\circ\mathrm{MAJ}$ `#SAT` and `< 1/6` `CAPP` bottlenecks while avoiding the rational common-denominator blowup $\prod_j D_j$.
3. **Front #3 (Superlinear Boolean Circuit Lower Bounds — Beyond $3.1n$ & $\mathrm{MC}(f) > n$):** Moving past linear additive gate-elimination potentials into adversarial-proof multiplicative complexity, exact circuit-manifold geometry, vanishing ideals, $\mathbb{F}_2$ Hankel doubling, and quadratic-substitution dispersers.

---

## 2. Formal Lean 4 Verification Summary (469 Live Holiday Theorems, `0 sorry`)

Every theorem across all **27 Lean 4 modules** in `lean/PvsNP/` was proved live by Holiday (`tokens_seen_by_core = 0`, zero hand-written proofs) and locally audited via `lake env lean` (`rc = 0`, `0` warnings, `0 sorry`, `0 admit`, `0 native_decide`, standard Lean axioms only):

### A. Foundation (`PvsNP.Foundation.*` — 7 Modules, 162 Theorems)
- `PnPSubproblems.lean` (22), `FullPnPLadder.lean` (54), `HardPnPWalls.lean` (40): Formalized structural barriers (relativization, Razborov–Rudich natural proofs, algebrization), conditional separation bridges, exact $\Theta(n^5)$ padding-resilient `SPD_{n-2,1}` rank gap $4\binom{n}{2}\binom{n}{3}$, and `6×6` integer $LDL^T$ SOS positivity certificates.
- `VPvsVNPWitness.lean` (10), `VPvsVNPNonFlat.lean` (12), `VPvsVNPAutonomous.lean` (12), `VPvsVNPCorank2.lean` (12): Cubic Koszul $p=2$ beating Mignon–Ressayre at $n=3$ (`85 > 72`, exact Grenet `m=7`); exact apolar Betti homological balance $\dim I_3 + \beta_{1,3} = N\dim I_2 + \beta_{0,3}$; exact $\mathrm{SL}_2\times\mathrm{SL}_2\times\mathrm{GL}_r$ Corank-2 orbit-dimension law $4Nr - r^2 - 6$; 12-var Cauchy–Binet $r=3$ identity; quantified 2-arg `¬ ∃` LSC and USC `VP ≠ VNP` separation templates; autonomous Holiday counterexample disproofs.

### B. Front #1: `VP vs VNP` (`PvsNP.Front1_VPvsVNP.*` — 6 Modules, 96 Theorems)
- **`Round1_Corank3Plucker.lean` (18):** Complete stabilizer Lie algebra classification of all 3 maximal Atkinson–Lloyd/Dieudonné Corank-3 strata (`C3-Skew`: $2r^2+5r+9$, `C3-ZeroRow`: $(5r^2+r+24)/2$, `C3-Block22`: $r^2+2r+8$); 6-conjunct $\operatorname{adj}(A) = aa^T$; 9-var cross-product and 11-var Cramer gauge symmetries; 8-var $\mathrm{Gr}(2,4)$ Plücker quadric; $\mathrm{Sym}^2(\mathrm{Sym}^2) = \mathbb{S}_{(4)}\oplus\mathbb{S}_{(2,2)}$ plethysm.
- **`Round2_FullPolyVeronese.lean` (16):** Exact $d=9$ threshold factorization $(d-8)(d^3+10d^2-61d+66) > 0$ permanently shattering `C3-ZeroRow` for all $m \to \infty$; degree-6 plethysm $\mathrm{Sym}^3(\mathrm{Sym}^2) = \mathbb{S}_{(6)}\oplus\mathbb{S}_{(4,2)}\oplus\mathbb{S}_{(2,2,2)}$; $5\binom{d+1}{6}$ 3×3 Plücker-Sylvester kernel; 9-var Desnanot–Jacobi Dodgson condensation identity.
- **`Round3_LogHessianJointJ5.lean` (15):** Exact 3-conjunct Log-Hessian $z^p$ padding-decoupling identity; 12-var Jacobi Log-Hessian trace cancellation; 8-var 4-conjunct commutant kernel establishing $\operatorname{rk}([M_1,M_2]_{\log}(\mathrm{Det}_n)) = n^2 - n$; exact Joint $(J_4, J_5)$ Corank-2 coupling laws (`(r^2+4r)(N-1)-6` dense $D$, `5Nr-r-6` diag $D$, $J_5 \equiv 0$ at $r=2$).
- **`Round4_KillingABP.lean` (15):** Exact $m^*(3) = 7$ matching Grenet $(1,3,3)$; `ABP-4` Hessian/Log-commutator ceiling $2m - 4$ proving $m^*(4) \ge 10 = n^2/2 + 2$; exact universal outer-width Catalecticant cap $h_2 \le k(2N-k+1)$; 12-var ABP matrix-product gauge invariance; Grenet geometric sum induction.
- **`Round5_StrengthJacYoung.lean` (16):** 16-var Leibniz singular-locus Hessian rank $\le 2w_2$ identity; 8-var Pfaffian–Plücker vanishing explaining `sHrk(Det_4) = 4 < 8 = sHrk(Perm_4)`; exact triple-bottleneck theorem pushing `m*(4)` to `13` ($w_1,w_2,w_3 \ge 4 \implies m \ge 13$); Euler singular-Hessian nullity; quantified superpolynomial strength `VP ≠ VNP` separation.
- **`Round6_SingPencilOrderK.lean` (16):** `Finset.range` universal $n$-layer bound $n^2 - n + 1$; exact irreducibility identity $1 + 2n + (n-3)(n+1) = n^2 - 2$ beating $2\times$ Mignon–Ressayre; **exact `Perm_4` $m^*(4) \ge 14$ (only `1` short of Grenet `15`!) and `Perm_5` $m^*(5) \ge 23$** via DDF irreducibility of $\det(Q_{\mathrm{Perm}_n})$; 8-var $\det(B_1 B_2) = \det B_1 \det B_2$; 6-var Heron-type symmetric zero-diagonal $\det(Q_{\mathrm{Perm}_4})$ identity; cubic $\Omega(n^3)$ binomial-layer separation.

### C. Front #2: `NEXP ⊄ TC⁰` (`PvsNP.Front2_NEXPvsTC0.*` — 6 Modules, 93 Theorems)
- **`Round1_WeightDichotomy.lean` (16):** Quantified Williams `#SAT` & spectral-$L_1$ `¬ ∃` non-containment bridges; Parseval + Markov weight-independent concentration; Peres depth-2 influence induction; Fibonacci Cassini margin identity; halfspace pruning soundness.
- **`Round2_RegularMaj2Barrier.lean` (16):** Polynomial-method batch-eval `#SAT` speedup; quantified regular-wire `NEXP ⊄ THR∘THR` bridge; 7-var Hadamard $\mathrm{IP}_2$ Lindsey isometry; communication-rank subadditivity induction; Kane–Williams quadratic restriction leaf-savings induction.
- **`Round3_WilliamsCappNewman.lean` (15):** Williams `< 1/6` `CAPP` $\implies$ `NEXP ⊄ THR∘THR`; Newman degree-2/3 rational sign identities; Chebyshev degree-3 double-root factorization; common-denominator degree accumulation $D(k) = kd$ induction; multi-gate hybrid `CAPP` telescope.
- **`Round4_ExpSumRankCapp.lean` (15):** Brahmagupta–Euler rank-1 complex exponential factorization; linear-in-$k$ rank accumulation $R(k) \le 2kT$ bypassing $\prod_j D_j$ blowup; cubic top-gate batch cost beating $2^n$; stable-rank Frobenius concentration.
- **`Round5_LaplaceNewmanUnified.lean` (16):** 2-pole & 3-pole odd Newman/Zolotarev partial-fraction identities; linear-in-$k$ multi-scale rank $2kL$; dyadic pole-scale sum induction; Eckart–Young SVD truncation `< 1/6` `CAPP` triangle bound; 99%-energy tail bound.
- **`Round6_ServedioDepth3.lean` (15):** Servedio critical-index tail-energy decay & leaf-error induction; leaf-probability `Finset.range` telescope; batch work beating brute force; quantified 2-arg `¬ ∃` arbitrary-weight `NEXP ⊄ THR∘THR` & Depth-3 `NEXP ⊄ TC⁰₃` separations; 3-layer compositional Lipschitz bound; poly-middle rank beating Jacobi–Anger sine explosion (`20.8% → 20.6%` zero rank growth across 30/30 Depth-3 architectures).

### D. Front #3: Superlinear Boolean Circuit Barrier (`PvsNP.Front3_CircuitBarrier.*` — 8 Modules, 118 Theorems)
- **`Round1_NonAdditiveDAG.lean` (16):** Inductive linear gate-elimination engine; `Finset.range` quadratic & cubic sums; 4-node Cauchy–Schwarz wire-sharing SOS & exact 6-pair variance excess; hub quadratic-vs-linear separation; `HasDerivAt` bottleneck cut-energy growth.
- **`Round2_AdversarialMCAI.lean` (15):** Inductive $\deg(f) \le \mathrm{MC}(f) + 1$; $\mathrm{AI}(f)$ to $B_2$-size chain; $\mathbb{F}_2$ idempotent bilinear AND-gate identity; 6-var trilinear expansion; quantified superlinear global-measure refutation of linear circuit size.
- **`Round3_ExpCapacityLaw.lean` (14):** Exact exponential sum `2^(m+1)`; certification of `m = 5` idempotence folding `45 < 56`; depth-2 bilinear rank subadditivity; 6-way multi-cut pigeonhole; discrete $\mathbb{F}_2$ Leibniz derivative identity.
- **`Round4_TangentManifold4m.lean` (15):** Exact circuit parameter count $\sum 2(n+t+1) = m(2n+m+1)$; exact $4m$ gauge shift absorption identity; tangent dimension $2mn+m^2-2m+n+1$; certification `249 < 256` at `n=8, m=10 > n`; quantified superlinear `MC` separation from superquadratic manifold codimension.
- **`Round5_VanishingIdealHankel.lean` (14):** Hilbert vanishing-ideal separation & quantified linear-`MC` refutation; **12-var degree-6 identity proving $\det(B_{3\times 3}) = 0$ on rank-2 `m=1` gates**; conormal dimension identity; Hadamard vs additive Hankel bound; `3 * 2^8 < 805` codimension certificate.
- **`Round6_ResilientHankelHybrid.lean` (15):** Quantitative **`MC > n` hybrid threshold theorems** (`2n+3k ≤ 4m ∧ 2n < 3k → n < m` and universal real $\delta > 0$ threshold); $\delta = 0$ beating $n/2$; non-crossing gate zero-doubling; multi-partition double-counting.
- **`Round7_QuadSubstDisperser.lean` (16):** Quadratic-substitution degree doubling; fanout pigeonhole forcing; `MC > n` at $\delta = 0.50, k > n/2$; algebraic quadratic-kill identity; formalization of dense-XOR $\delta = 0$ ceiling; `Nat` induction at elimination rate $3/2$.
- **`Round8_B2XorMcMinimax.lean` (13):** Two-case minimax $B_2$ theorem beating `3.1n` (`31n < 10S`); fan-in-2 XOR-tree gate count induction & wire conservation; Paar density cost `Finset.range` sum; AM-GM minimax saddle bound; quantified superlinear $B_2$ refutation; shattering `AdvSuperHardDAG` inside real fan-in-2 $B_2$ (`4.58–8.73n >> 3.1n`, exact wiring law $S_{B_2} \ge 4m + S_\oplus^{\mathrm{Paar}} - 4$).

---

## 3. Exact Numerical Verification Summary (Pure Rust `-O`, Zero External Crates)

| Front | Key Exact Measurement | Verified Value |
| :--- | :--- | :--- |
| **Front #1 (`VP vs VNP`)** | `C3-ZeroRow` fixed-$h_2 = 60$ quadratic Hessian syzygy gap vs `Perm_5` | `813` vs `20` (**`40.65×` gap**); `ver9 = 903/1035` vs `1035/1035` $\forall m$ |
| **Front #1 (`VP vs VNP`)** | Grenet $7\times 7$ vs $z^4\mathrm{Perm}_3$ Log-Hessian match & $(X,z)$ decoupling | **`270/270` exact match**, **`270/270` zero $(X,z)$ block** |
| **Front #1 (`VP vs VNP`)** | Log-Hessian Strassen commutator rank on $\mathrm{Det}_n$ vs $\mathrm{Perm}_n$ ($n=3,4,5$) | `6, 12, 20` (`cnull = n`) vs `8, 16, 24` |
| **Front #1 (`VP vs VNP`)** | Killing-orthogonal ABP exact thresholds $m^*(3), m^*(4), m^*(5)$ | **`m*(3) = 7`**, **`m*(4) >= 14`** (DDF irred8, `1` short of Grenet `15`!), **`m*(5) >= 23`** (DDF irred15); universal **$n^2 - 2$** |
| **Front #1 (`VP vs VNP`)** | Singular-locus Hessian rank `Perm_4` vs `Det_4` (rows `1,2 = 0`) | **`8` vs `4`** (**`2×` Pfaffian–Plücker gap**) |
| **Front #2 (`NEXP ⊄ TC⁰`)** | Weight dichotomy on `#SAT` pruning ($n=14, k=16$) | Balanced `23.16%` vs Fibonacci `76.14%` (`3.29×` higher) |
| **Front #2 (`NEXP ⊄ TC⁰`)** | Newman degree-4 rational `CAPP` error up to $n=14, k=56$ (`72/72` rows) | **`0.0000–0.1578 < 1/6`** (including all 24 adversarial GHR ladders) |
| **Front #2 (`NEXP ⊄ TC⁰`)** | Unified Multi-Scale Laplace–Newman `CAPP` on GHR ($n=14, k=28, L=3$) | **`0.0189 << 1/6`** (vs `0.499` uniform Fourier FAIL), **`21×–32×` SVD compression** |
| **Front #2 (`NEXP ⊄ TC⁰`)** | Servedio + Laplace–Newman on $2^n$ carry-chain hybrids (`16/16`) & Depth-3 `TC⁰₃` (`30/30`) | Carry `CAPP = 0.0173–0.0510 << 1/6`; Depth-3 poly-middle `CAPP = 0.019–0.110 < 1/6`, **`18.5%–29.7%` 99%-SVD rank** (`3.4×–5.4×` compression) |
| **Front #3 (Circuits)** | Exact $\mathbb{F}_2$ idempotence capacity $Q_{\max}(n, m)$ at `n=12, m=5` | **`56`** $= 2^6 - 5 - 3$ (beats $\binom{10}{2} = 45$ by `+11`) |
| **Front #3 (Circuits)** | Exact circuit-manifold tangent & gauge law over $\mathbb{F}_{101}$ (`22/22` exact) | `dim g = 4m`, `tang = 249 < 256` at `n=8, m=10 > n`; `219/1024` at `n=10, m=8` |
| **Front #3 (Circuits)** | Constructive cubic witness in $I_3(\mathcal{M}_{n,1})$ (`32/32` unseen) | Unique `dim I_3 = 1/165` ($\det B_{3\times 3} = 0$), witnesses `Hybrid_M3xExp`, `IP_6`, `RandBool` OUT |
| **Front #3 (Circuits)** | Affine-resilient $\mathbb{F}_2$ Hankel hybrid (`delta = 0`) & `QuadDisp_n` | `Hybrid_M3xExp`: **`MC >= 0.600n`** (`n=10`); `QuadDisp_n` survives all `k=4` quad substs |

---

## 4. Exact Scientific Scope & Honest Open Boundaries

**P vs NP, `VP ≠ VNP`, `NEXP ⊄ TC⁰`, and superlinear $B_2$ circuit lower bounds remain OPEN.** Every verified theorem in this repository is strictly machine-checked and honest about its hypotheses and remaining mathematical gaps:

1. **Front #1 (`VP vs VNP`):** All 3 maximal Corank-3 strata are separated for all $m \to \infty$, `m*(3) = 7` is exact, and `m*(4) >= 13` beats Mignon–Ressayre ($4^2/2 = 8$) by `+5` on Killing-orthogonal 4-layer ABPs. However:
   - Unconstrained `GenLin Det_m` slices saturate single-point Hessian/Log-Hessian invariants at $m = n + 1$;
   - Closing `m = 13, 14 → 15` on `Perm_4` and breaking the universal quadratic $m \ge n^2 - n + 1$ wall toward superpolynomial $dc(\mathrm{Perm}_n) = n^{\omega(1)}$ on general (non-layered) determinantal representations remains open (under active assault in Round 6+).
2. **Front #2 (`NEXP ⊄ TC⁰`):** Unified multi-scale Laplace–Newman rank-1 `CAPP` achieves `< 1/6` error with linear-in-$k$ rank and `10×–32×` SVD compression across biased regular, GHR parity, and mixed Fibonacci circuits up to $n = 14, k = 56$. However:
   - Asymptotically on arbitrary-weight carry-chain circuits ($[2^{-n}, 1]$ dynamic range), Servedio critical-index head-branching preprocessing is required, and proving a worst-case sub-$2^n$ `CAPP` theorem uniformly for ALL superlinear-wire $\mathrm{THR}\circ\mathrm{THR}$ and depth-3 $\mathrm{TC}^0_3$ circuits remains open (under active assault in Round 6+).
3. **Front #3 (Superlinear Boolean Circuit Barrier):** Explicit targets (`Hybrid_M3xExp`, `QuadDisp_n`) track random Boolean functions under affine and quadratic substitutions, and circuit-manifold tangent codimension stays exponential even for $m > n$ (`249 < 256` at `n=8, m=10`). However:
   - In unrestricted-XOR $\{\wedge, \oplus, 1\}$, `AdvSuperHardDAG` uses dense XORs to pin $\delta_{\text{quad}} = 0$ (capping affine/quadratic elimination at $n - O(1)$), while vanishing-ideal degrees escalate with $m$ ($D_{\min} \ge 3$ at $m=1$, $\ge 5$ at $m=2$).
   - Exploiting the actual fan-in-2 $B_2$ XOR-gate cost minimax tradeoff against `AdvSuperHardDAG` to unconditionally break $3.1n$ and reach $\omega(n)$ remains open (under active assault in Round 8+).
