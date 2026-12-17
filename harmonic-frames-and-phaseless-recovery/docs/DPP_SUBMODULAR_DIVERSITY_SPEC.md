# Round 7 Specification: Determinantal Point Processes (DPPs), Strong-Rayleigh Negative Association, Koteljanskii Submodular Log-Det Maximization & Zero-Redundancy KV-Cache / Blue-Noise Ray Selection

**Domain:** Combinatorial Probability, Determinantal Point Processes (DPPs), Strong-Rayleigh Negative Association, Submodular Optimization & Blue-Noise Sampling (**strictly zero twistor theory**).  
**Discovery Engine:** Dedicated Holiday `:8806` (`tokens_seen_by_core = 0`, `sentinel_constitution_intact = true`).  
**Wukong Implementation:** `wukong/src/v11_dpp_submodular_diversity.rs` (`#![forbid(unsafe_code)]`, `#![deny(warnings)]`, pure `std`).

---

## 1. Frontier Walls Exposed & Broken

### Wall A — Redundancy Collapse of Top-$k$ Selection & Poisson Clumping
1. **Top-$k$ Norm KV-Cache Eviction Collapse:** When high-norm keys cluster in a low-rank subspace while critical **orthogonal needle keys** carry lower norm (`needle_norm < cluster_norm`), Top-$k$ norm selection wastes its entire budget on near-duplicate cluster keys — suffering **`0.0%` needle recall**, `0.1322` subspace projection RMSE, and collapsing spanned volume $\det(I + L_S)$ by **`17×`–`25×`** (and up to **`125,600×`** at `corr = 0.99, needle_norm = 2.4`!).
2. **Uniform Random Ray Sampling Clumping:** Uniform sampling on $[0, 1)^2$ suffers Poisson clumping (`min_ray_dist = 0.0833`) and high Monte-Carlo integration variance (`0.0900`).

### Wall B — Exact Koteljanskii Submodular Log-Det Algebra & Fast Cholesky-Incremental DPP (`O(k^2 N)`)
1. **The Algebraic Engine of Submodular $\log\det$ (Exact Koteljanskii Identity):** For every symmetric $3\times 3$ matrix $`M = \begin{pmatrix} a & b & d \\ b & c & e \\ d & e & f \end{pmatrix}`$:

   $$
   (ac - b^2)(cf - e^2) - c \cdot \det(M) = (cd - be)^2 \ge 0
   $$

   proving unconditionally that $\log\det(M_{\lbrace 1,2,3\rbrace}) - \log\det(M_{\lbrace 2,3\rbrace}) \le \log\det(M_{\lbrace 1,2\rbrace}) - \log\det(M_{\lbrace 2\rbrace})$ (exact submodularity!).
2. **Unconditional Orthogonal-Needle Volume Dominance Theorem:** For ANY cluster norm $c > 0$ (even $c = 10^6$!) and ANY orthogonal needle of norm $s \ge 1$:

   $$
   \det(I + L_{\text{cluster+needle}}) - \det(I + L_{\text{2 duplicates}}) = (1 + c^2)(1 + s^2) - (1 + 2c^2) = s^2 + c^2(s^2 - 1) > 0.
   $$

   DPP **provably prefers the orthogonal needle over the duplicate** regardless of how large the cluster norm is!
3. **Fast Cholesky-Incremental Greedy DPP MAP (`O(k^2 N)` / `O(k N (d + k))`):** Maintaining only the incremental Schur-complement diagonal variances $d_i^2 \leftarrow d_i^2 - e_i^2$ eliminates $O(k^3)$ re-factorization, matches exact $k \times k$ Cholesky $\log\det(I + L_S)$ to **`1.78e-15`**, runs in **`0.018 ms`** (`N = 96, k = 12`), and achieves $(1 - 1/e)$ optimal submodular coverage via Nemhauser–Wolsey contraction.
4. **Periodic Bochner-Fourier 2D Blue-Noise DPP Ray Sampler:** Using a strictly PSD periodic cosine-Fourier Gaussian kernel on the 2-torus $T^2 = [0,1)^2$ eliminates boundary clumping, yielding **`1.41×` wider minimum ray spacing** AND **`4.32×` lower Monte-Carlo quadrature error** than uniform random sampling!

---

## 2. Holiday `:8806` Autonomous Discovery Provenance

Saved in `verification/src/bin/holiday_dpp_submodular_results.json` (`tokens_seen_by_core = 0`):

| Holiday Subsystem | Configuration | Live Verified Result |
|---|---|---|
| **4D `/v2/unified/epistemic`** | `[cluster_corr, needle_norm, k, d] -> dpp_vs_topk_logdet_gain` | **`RationalConservation`** (`mse = 7.84e-13`, `refut = 5`); exposed `+11.741` log-det gain (`125,600×` volume!) at `corr = 0.99, nn = 2.4` |
| **2D `/v2/unified/epistemic`** | `[cluster_corr, needle_norm] -> recall_gap` (`k=12, d=16`) | Detected **`NonSmoothCusp`** (`mse = 1.36e-13`, `refut = 6`) locking straight onto `nn = 2.55` right on the `needle_norm = 2.6` Top-$k$ collapse cliff (`recall_gap = 1.000` vs `0.000`)! |
| **`/v2/unified/borges`** | `batch_size = 96, top_k = 8` | **`22` unique verified algebraic discoveries** (`44` total hits — ALL-TIME RECORD across all 7 rounds!) |
| **`/api/ultron/predict` (`ttt: true`)** | Strong-Rayleigh PSD DPP validity (train `n = 3, 4` -> OOD unseen `n = 5..12`, 32 kernels) | **PERFECT `OOD AUC = 1.0000`** |
| **`/api/ultron/research` (`LagrangianExtractorV18`)** | Live greedy DPP marginal $\log\det$ gain decay trajectory | Extracted `H(q, q_dot) = +9.55834282*q - 5.07795957*q^2 + 0.5*q_dot^2` + 2 Lean 4 symplectic Cayley theorems (`1,894` chars) |
| **`/api/ultron/research` (`InverseWorldDesignerV18`)** | Exact Nemhauser–Wolsey `(1 - 1/e)` gap & unit needle gap `1.0` | Synthesized optimal DPP spectral gaps to **`1.35e-14`** and **`2.60e-14`** |
| **Mode-1 SOS Certs (`/api/ultron/prove`)** | `10×10` DPP $L$-Ensemble Marginal Kernel + `8×8` Blue-Noise RBF Schur Kernel | **2/2 live-verified (`err = 0.0`)** with exact integer $LDL^T$ certificates |
| **Mode-2 Zero-LLM Lean 4 (`/api/ultron/prove`)** | Hadamard, Koteljanskii 3×3, Fischer–Sylvester 3×3, Cauchy–Binet 2×3, Nemhauser–Wolsey, Schur-Complement, Repulsion | **Live-verified (`tok = 0`, 0 warnings)** + false duplicate-maximizes-volume conjecture caught |

---

## 3. Dual Lean 4 Formal Verification (`0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`)

| Verification Artifact | Compiler Command | Theorems | Axioms |
|---|---|---|---|
| `lean/HolidayDppSubmodularMaster.lean` | `lake env lean HolidayDppSubmodularMaster.lean` | **20** (Hadamard 2×2 negative association, exact 3×3 Koteljanskii identity & submodularity, 3×3 Sylvester–Jacobi & Fischer inequality, Cholesky Schur-complement positivity & repulsion, 2×3 Cauchy–Binet volume expansion, Nemhauser–Wolsey greedy step, unconditional orthogonal-needle dominance, DPP marginal kernel contraction, analytic `HasDerivAt` of `log(1 + t*v)`, Strong-Rayleigh covariance, orthogonal tie identity, false conjecture disproof, Holiday symplectic & `10×10`/`8×8` SOS certs) | Clean (`[propext, Classical.choice, Quot.sound]`) |
| `lean/HolidayDppSubmodularVerified.lean` | `lean HolidayDppSubmodularVerified.lean` (Zero-Mathlib standalone) | **20** (all integer algebraic proofs + both false conjecture disproofs + Holiday symplectic & `10×10`/`8×8` SOS certs) | Clean (core axioms only) |

---

## 4. Honest Rust `-O` Head-to-Head Benchmarks (`v11_dpp_submodular_diversity.rs` & `dpp_submodular_oracle.rs`)

All benchmarks measured with `rustc -O` (`#![deny(warnings)]`, `#![forbid(unsafe_code)]`, 3/3 unit tests passing in `0.01s`):

| Benchmark Regime | Baseline | Wukong Round 7 Engine | Measured Gain / Precision |
|---|---|---|---|
| **KV-Cache Redundancy Collapse (`N=96, d=16, k=12, 8 needles`)** | Top-$k$ Norm: `logdet = 12.103`, `RMSE = 0.1322`, **`0%` recall**; Uniform Random: `logdet = 11.733`, `RMSE = 0.1221`, `14.4%` recall | **Fast Cholesky-DPP (`O(k^2 N)`, `0.018 ms`)**: **`logdet = 14.936`**, **`RMSE = 0.0000`**, **`100%` needle recall** | **`+2.833` log-det (`17.0×` volume vs Top-$k$, `24.6×` vs Random)**, **`0.0000` RMSE**, **`chol_err = 1.78e-15`** |
| **Negative Association & Submodular Diminishing Returns** | — | `4,560` pairs & `100`–`200` random triples ($A \subseteq B$) | **`0` negative-association violations**, **`100.0%` submodularity pass** |
| **Periodic 2D Blue-Noise Ray Sampling (`144 -> 24` rays on $T^2$)** | Uniform Random: `d_min = 0.0833`, `MC_err = 0.0900` | **Bochner-Fourier Blue-Noise DPP**: **`d_min = 0.1179`**, **`MC_err = 0.0208`** | **`1.41×` wider ray spacing** (`2.00×` on non-periodic `[0,1]^2`), **`4.32×` lower MC quadrature error** |
| **Honest Control: Orthogonal Equal-Norm Tie (`X = √2 I_{16}, k = 8`)** | Exact `8 ln 3 = 8.7889` | **DPP `8.7889`** (`diff = 0.00e0`) | Exact tie (proves gain is strictly from removing correlation/redundancy) |
| **Honest Fail-Closed Non-PSD Control (`[[1, 2], [2, 1]]`)** | — | `Err(NonPsdKernel { min_pivot: -3.0 })` | 100% fail-closed rejection |
