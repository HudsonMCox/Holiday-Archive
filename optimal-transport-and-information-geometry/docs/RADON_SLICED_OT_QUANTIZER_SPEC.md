# RADON_SLICED_OT_QUANTIZER_SPEC.md
**Wave-11 Technical Specification: Nonlinear Radon-Sliced Optimal Transport (GSW), Minimal-Projection Spherical $t$-Design Quadrature & Ma–Trudinger–Wang (MTW) Monge-Ampère Curvature Guards for Zero-Calibration Heavy-Tail Tensor/KV Quantization**

> **Strict Mathematical Scope:** Pure Optimal Transport, Generalized Radon Transforms, Spherical/Projective $t$-Designs, and 4th-Order Ma–Trudinger–Wang (MTW) Monge-Ampère Regularity — **strictly zero twistor theory**.

---

## 1. Problem & Exposed Baseline Failures

Standard quantization and optimal-transport pipelines suffer three simultaneous mathematical failures on heavy-tailed anisotropic neural weight and KV-cache tensors (Student-$t_\alpha$ with $\alpha \in [2.2, 4.0]$, anisotropy condition number $\kappa = 20\text{--}100$, or $2\text{--}3\%$ attention-sink outlier spikes):

1. **Monte Carlo Sliced Wasserstein (SW) Variance Explosion at Low Slice Counts ($L = 8..32$):**
   Random projections $\theta_1, \dots, \theta_L \sim \mathrm{Unif}(S^{d-1})$ violate the spherical 2-design isotropy identity $\frac{1}{L}\sum \theta_\ell \theta_\ell^T = \frac{1}{d}I_d$ and 4-design kurtosis identity $\frac{1}{L}\sum (\theta_\ell \cdot u)^4 = \frac{3}{d(d+2)}\lVert u\rVert^4$, yielding `20%–28%` relative RMSE at $L = 12$. Conversely, full log-stabilized Sinkhorn-OT scales as $O(N^2 \cdot T)$ (`> 200×` slower at $N = 256$) and suffers entropic covariance shrinkage.
2. **4th-Order Ma–Trudinger–Wang (MTW) Curvature Obstructions Under Naive Warped Costs:**
   Replacing Euclidean quadratic transport with naive heavy-tail costs triggers severe Monge-Ampère regularity obstructions:
   - **Log-Cauchy cost** $c_{\log}(x,y) = \frac{1}{2\gamma^2}\ln(1 + \gamma^2\lVert x-y\rVert^2)$ suffers a Legendre/twist degeneracy cusp at $\gamma \lVert x-y\rVert = 1$, where $h_{11}(r) = \frac{1 - \gamma^2 r^2}{(1+\gamma^2 r^2)^2} < 0$ for $\gamma r > 1$ (non-convex $c$-subdifferentials and tearing transport maps).
   - **Power-law cost** $c_p(x,y) = \frac{1}{p}\lVert x-y\rVert^p$ ($p > 1, p \neq 2$) violates MTW(0) globally because its orthogonal MTW eigenvalues satisfy $S_A \cdot S_B = -\frac{(p-2)^2(2p-1)}{(p-1)^2} < 0$ (Loeper obstruction).
3. **Uniform INT4 Heavy-Tail Collapse:**
   Min-max uniform 16-level quantization stretches its dynamic range to extreme outliers, crushing 95% of bulk weights into 2–3 bins (`10.42 dB` SQNR on KV-cache outlier channels; `13.75 dB` SQNR and `0.4570` $W_2^2$ distortion on Student-$t_{2.5}$, $\kappa = 30$).

---

## 2. Holiday (`local Holiday engine`) Autonomous Discovery & Invention Provenance

All discoveries were driven by our dedicated upgraded Holiday server (`:8805`, `tokens_seen_by_core == 0`, `sentinel_constitution_intact == true`) backed LIVE by the compiled pure-Rust blind oracle `verification/src/bin/radon_ot_mtw_oracle.rs` (results archived in `verification/src/bin/holiday_radon_ot_results.json`):

| Holiday Endpoint | Experiment / Input | Autonomous Discovery & Quantitative Result |
|---|---|---|
| `POST /v2/unified/epistemic` (`d_in = 3`) | Blind 3D MTW curvature landscape $[\gamma, \beta, r] \mapsto S_{\min}$ (5 closed-loop rounds) | Triggered 6–8 Popperian refutations/round; identified `NonSmoothCusp` (`mse = 2.25e-13`) separating MTW(s)-positive Relativistic Pseudo-Huber ($\beta = 0$) from Log-Cauchy cusps ($\beta > 0, \gamma r > 1$) |
| `POST /v2/unified/epistemic` (`d_in = 3`) | Blind 3D $t$-design variance collapse $[\alpha, \log_{10}\kappa, 1/L] \mapsto \log_{10}(\mathrm{Var}_{\mathrm{MC}} / \mathrm{Var}_{t\text{-des}})$ | Identified `RationalConservation` / `NonSmoothCusp` scaling (`mse = 2.76e-13`), probing `592.6×` ($L=8$) to `2012.1×` ($\kappa=63.1$) variance collapse regimes |
| `POST /v2/unified/epistemic` (`d_in = 2`) | Blind 2D optimal heavy-tail Radon warp $[\alpha, \gamma] \mapsto \Delta\mathrm{SQNR}_{\mathrm{dB}}$ (5 closed-loop rounds) | Converged on `RationalConservation` ridge ($\gamma^{st} \in [0.10, 0.45]$, yielding `+3.04 dB` to `+5.40 dB` over uniform INT4) |
| `POST /v2/unified/borges` | 10-realm combinatorial & algebraic mining (`batch_size = 128, top_k = 6`) | Executed all 10 realms (`tokens_seen_by_core = 0`), validating algebraic frame/coding structure search |
| `POST /api/ultron/research` (`InverseWorldDesignerV18`) | Target spectral operator matching 24-cell frame contraction gap `E_0 = 0`, $\Delta = d/L = 4/12 = 1/3$ | Synthesized exact operator (`eigenvalues = [0.0, 0.333333, 0.333333, 4.866804]`, `e0_error = 1.49e-16`, `gap_error = 4.72e-15`, `commutant_dim = 10` in 8 iters) |
| `POST /api/ultron/research` (`LagrangianExtractorV18`) | Exact 12-point $[t, q, \dot{q}]$ Benamou–Brenier warped Radon-OT geodesic trajectory ($\gamma = 0.65$) | Extracted closed-form continuous Lagrangian $L(q,\dot{q}) = 1.2102 q - 0.1798 q^2 + 0.5000 \dot{q}^2 + 0.0800 q^3 - 0.0461 q \dot{q}^2 + 0.0101 \dot{q}^3$ with **`euler_lagrange_rms = 4.46e-6`** |
| `POST /api/ultron/predict` (`ttt: true`) | Dimensionless bounded invariants $[1/(1+u^2), \beta, (1-\beta)/\sqrt{1+u^2}, \beta(1-u^2)/(1+u^2)]$ (`n_ctx=32` small $\gamma \le 0.9$, `n_qry=45` unseen $\gamma \in \lbrace 1.4, 1.9, 2.5\rbrace$) | Achieved **`OOD AUC = 0.9933`** and **`OOD Accuracy = 97.78%`** distinguishing MTW-regular vs MTW-violating transport geometries |
| `POST /api/ultron/prove` (Mode 1 SOS) | `8x8` MTW + Monge-Ampère Hessian (`dim=8`), `6x6` 24-cell frame (`dim=6`), `6x6` Benamou–Brenier metric (`dim=6`) | **3/3 exact `rationalization_error = 0.0`** integer $LDL^T$ SOS certificates (`lean4_kernel_and_axioms_verified`) |
| `POST /api/ultron/prove` (Mode 2 Mathlib4) | Live Zero-LLM Lean 4 + Mathlib4 conjectures + 1 false Log-Cauchy global convexity conjecture | **15/15 proved theorems** + **1/1 kernel-verified counterexample disproof** (`g = -2, r = -2 => E = -15 < 0`) |

---

## 3. Core Mathematical Architecture

### 3.1 Exact 24-Cell ($F_4$) Spherical 5-Design Frame (`L = 12` in $\mathbb{R}^4$)
We replace Monte Carlo slices with the 12 antipodal projective lines of the 24-cell in $\mathbb{R}^4$:

$$
\{e_1, e_2, e_3, e_4\} \cup \Bigl\{\tfrac{1}{2}(1, \pm 1, \pm 1, \pm 1)\Bigr\}.
$$

- **Purely dyadic `{0, +-1, +-0.5}` entries:** zero irrational constants and zero multiplications in the inner product (`project_24cell_r4`).
- **Exact Spherical 2-Design Isotropy:** $\frac{1}{12}\sum_{\ell=1}^{12} (\theta_\ell \cdot u)^2 = \frac{1}{4}\lVert u\rVert^2$ (exact inverse frame factor $d/L = 4/12 = 1/3$).
- **Exact Spherical 5-Design (Degree-4) Kurtosis:** $\frac{1}{12}\sum_{\ell=1}^{12} (\theta_\ell \cdot u)^4 = \frac{1}{8}\lVert u\rVert^4 = \frac{3}{4(4+2)}\lVert u\rVert^4$.
- For $\mathbb{R}^3$ workloads, we also provide the tight golden-ratio icosahedral 5-design ($L = 6 = \binom{3+1}{2}$, meeting the exact Delsarte–Goethals–Seidel bound).

### 3.2 MTW(s) Relativistic Pseudo-Huber Cost & Diffeomorphic Pullback Warp
- **Globally Strict MTW(s) Cost:** $c_{\mathrm{rel}}(x,y) = \frac{1}{\gamma^2}(\sqrt{1 + \gamma^2\lVert x-y\rVert^2} - 1)$ has exact 4th-order MTW eigenvalues $S_A = \gamma^2/s$ and $S_B = \gamma^2/s^3$ ($s = \sqrt{1+\gamma^2 r^2}$), and by Bessel's inequality $a^2 + b^2 \le r^2$:

  $$
  \mathfrak{S}_{c_{\mathrm{rel}}}(z)[\xi, \eta] \ge \frac{\gamma^2}{(1 + \gamma^2\|z\|^2)^{3/2}} \|\xi\|^2 \|\eta\|^2 > 0 \quad \forall z \in \mathbb{R}^d, \; \xi \perp \eta.
  $$

- **Globally MTW-Flat Pullback Warp for Zero-Calibration INT4 Quantization:**

  $$
  \Phi_\gamma(x) = \frac{1}{\gamma}\operatorname{asinh}(\gamma x), \qquad \Phi_\gamma^{-1}(u) = \frac{1}{\gamma}\sinh(\gamma u).
  $$

  Because $\Phi_\gamma$ is a global $C^\infty$ diffeomorphism, its pullback quadratic cost $\frac{1}{2}\lVert \Phi_\gamma(x) - \Phi_\gamma(y)\rVert^2$ has identically vanishing MTW tensor ($\mathfrak{S} \equiv 0$, zero tearing cusps) and compresses polynomial heavy tails logarithmically into a uniform 16-level warped grid.
- **Zero-Calibration Kurtosis-Adaptive Guard:** For each channel block, excess kurtosis and crest factor are computed on-the-fly (`estimate_zero_calibration_warp_gamma`). On light-tailed/uniform tensors ($\kappa_{\text{exc}} \le 0.6$, crest $\le 3.2$), $\gamma$ automatically collapses to **`0.0`** so uniform quantization is preserved with zero penalty.

### 3.3 Deterministic 24-Cell Iterative Radon-OT Polishing
Given decoded quantized points $Y$ and reference distribution $X$ in warped space $U = \Phi_\gamma(X)$, each $O(L N \log N)$ iteration computes exact 1D monotone rearrangement (quantile matching) along all 12 directions of the 24-cell and applies the exact 2-design inverse frame update $\Delta U_i = \frac{\eta}{3}\sum_{\ell=1}^{12} \bigl(Q_\ell(X) - Q_\ell(Y)\bigr)\theta_\ell$ with step size $\eta \in (0, 1)$ (formally proved $L^2$-contractive).

---

## 4. Dual Lean 4 Formal Verification Summary

Both suites compile with **exit code 0, `0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`**, and clean `#print axioms` (`[propext, Classical.choice, Quot.sound]` or empty):

1. **Mathlib4 Master Suite** (`lean/HolidayRadonOTMongeAmpereMaster.lean`, verified via `lake env lean HolidayRadonOTMongeAmpereMaster.lean`):
   - **18 verified theorems + 1 kernel-verified Holiday counterexample disproof = 19 declarations** (15 proved live zero-LLM on Holiday `:8805` + 1 Holiday disproof + 3 analytic/algebraic companion proofs):
     - 1D Hardy–Littlewood–Pólya monotone rearrangement optimality, 2×2 Kantorovich–Radon weak duality, iterative Radon-OT $L^2$ contraction, Cauchy–Schwarz projection bound
     - Exact 24-cell $\mathbb{R}^4$ 2-design isotropy & 4-design kurtosis identities, exact icosahedral $\mathbb{R}^3$ 2-design & golden-ratio 4-design kurtosis identities, 4-slice variance non-negativity, `Matrix.trace` additivity
     - Exact Relativistic Pseudo-Huber MTW eigenvalues ($S_A = \gamma^2/s, S_B = \gamma^2/s^3$), Bessel MTW(s) strict positivity, Log-Cauchy Legendre cusp obstruction, Holiday counterexample disproof `ygg_conjecture_disproof_log_cauchy_global`, Loeper power-law MTW obstruction ($p \neq 2$), Monge-Ampère 2×2 determinant AM-GM & Cholesky Minkowski superadditivity
     - Analytic `HasDerivAt` proofs for inverse Radon warp $\sinh(\gamma u)$ and pullback metric denominator $1 + \gamma^2 q^2$.
2. **Standalone Zero-Mathlib Suite** (`lean/HolidayRadonOTMongeAmpereVerified.lean`, verified via Lean `v4.37.0`):
   - **16 standalone theorems + 3 verbatim live Holiday Mode 1 SOS certificates = 19 verified declarations**, including:
     - `holiday_sos_cert_mtw_monge_ampere_8x8` (`dim = 8`, `scale_m = 940799990239223280`, `err = 0.0`)
     - `holiday_sos_cert_tdesign_24cell_frame_6x6` (`dim = 6`, `scale_m = 504`, `err = 0.0`)
     - `holiday_sos_cert_benamou_brenier_radon_6x6` (`dim = 6`, `scale_m = 1410567956785680`, `err = 0.0`).

---

## 5. Honest Head-to-Head Rust `-O` Benchmarks (`v11_radon_sliced_ot_quant.rs`)

Measured via compiled pure-Rust `rustc --edition 2021 -O --test` under `#![deny(warnings)]` (4/4 unit tests passing in `0.02s`, zero external crates, zero panicking `.unwrap()/.expect()/.clamp(` in non-test code, volatile `zeroize()` + `Drop` on all structs):

### 5.1 Sliced-OT Estimator Accuracy & Speed ($N = 256$, Student-$t_{2.5}$, $\kappa = 30$)

| Method | Slices $L$ | Rotation-Invariant Rel. RMSE | Variance Reduction vs MC-12 | Wall-Clock Latency | Speedup vs Sinkhorn |
|---|---:|---:|---:|---:|---:|
| Log-Stabilized $O(N^2)$ Sinkhorn ($\varepsilon=0.05$, 40 iters) | N/A | Entropic-biased | — | `15.353 ms` | `1.0×` |
| Random Monte Carlo SW | `12` | `27.87%` | `1.0×` | `0.060 ms` | `~255×` |
| **Holiday 24-Cell Spherical 5-Design SW** | **`12`** | **`2.88%`** | **`93.7×`** | **`0.0683 ms`** | **`224.8×`** |

*(Exact 24-cell quadrature verification error: `err_deg2 = 0.00e0`, `err_deg4 = 8.88e-16`.)*

### 5.2 Zero-Calibration INT4 Quantization (`4.38 bpp`, $N = 512$ 4D blocks = `2,048` params)

| Workload | Method | SQNR (dB) | 4×4 Covariance Rel. Error | 24-Cell $W_2^2$ Distortion |
|---|---|---:|---:|---:|
| **Heavy-Tail Anisotropic** (Student-$t_{2.5}, \kappa=30$) | Uniform INT4 Baseline | `13.75 dB` | `0.0338` | `0.4570` |
| **Heavy-Tail Anisotropic** (Student-$t_{2.5}, \kappa=30$) | Holiday MTW-Safe Warp INT4 (zero-cal) | `17.52 dB` (`+3.77 dB`) | — | — |
| **Heavy-Tail Anisotropic** (Student-$t_{2.5}, \kappa=30$) | **Holiday MTW-Safe Warp + 2-Step 24-Cell Radon-OT** | **`17.64 dB` (`+3.89 dB`)** | **`0.0076` (`4.45×` lower)** | **`0.1025` (`4.46×` lower)** |
| **KV-Cache Outlier Channels** (`2.5%` `11×` spikes) | Uniform INT4 Baseline | `10.42 dB` | — | — |
| **KV-Cache Outlier Channels** (`2.5%` `11×` spikes) | **Holiday MTW-Safe Zero-Calibration INT4** | **`17.14 dB` (`+6.72 dB`)** | — | — |
| **Negative Control: i.i.d. Uniform $[-1, 1]^4$** | Uniform INT4 Baseline | `23.60 dB` | — | — |
| **Negative Control: i.i.d. Uniform $[-1, 1]^4$** | **Holiday Adaptive Zero-Cal INT4 ($\gamma_{\max} = 0.0000$)** | **`23.60 dB` (`+0.00 dB`, exact fallback)** | — | — |
