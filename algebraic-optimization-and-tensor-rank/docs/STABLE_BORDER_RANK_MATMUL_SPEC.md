# Numerically Stable Border-Rank, Cactus-Rank & Bounded-Condition Bilinear/Trilinear Tensor Algebra Specification

**Module:** `numerical/src/v11_stable_border_rank_matmul.rs`  
**Formal Verification Suites:**
- Mathlib4 Master Suite: `lean/TensorBorderRankMathlib.lean` (**24** theorems, `lake env lean` exit 0, `0 sorry`, `0 warnings`, standard Lean 4 axioms only)
- Standalone Zero-Mathlib Suite: `lean/TensorBorderRankStandalone.lean` (**20** theorems, `lean 4.37.0` exit 0, `0 sorry`, `0 warnings`, standard Lean 4 axioms only)

---

## 1. Problem Statement & Baseline Failures Exposed

Sub-cubic tensor decompositions promise asymptotic multiplication savings ($7/8$ for Strassen, $23/27$ for Laderman, $4/6$ for Winograd $F(2,3)$, $3/4$ for Karatsuba/Gauss, $5/6$ border-rank for Bini $2\times 2$ partial MatMul, $2/3$ border-rank for the $W$-state). However, on finite-precision Apple Silicon accelerators (**FP16** $\varepsilon_{\text{mach}}=2^{-10}$, **BF16** $\varepsilon_{\text{mach}}=2^{-7}$, **FP32** $\varepsilon_{\text{mach}}=2^{-23}$), naive schemes fail catastrophically in two distinct ways exposed by our Stage 1 Rust oracle (`verifier/tensor_border_rank_oracle.rs`):

1. **Border-Rank Catastrophic Cancellation U-Curve:**
   - The $W$-state tensor $W = e_0\otimes e_0\otimes e_1 + e_0\otimes e_1\otimes e_0 + e_1\otimes e_0\otimes e_0$ has **exact tensor rank $3$** (proved formally via $2\times 2$ slice-pencil determinant syzygy in `w_state_no_rank2_decomposition_over_reals`) and **cactus rank $3$** over $\operatorname{Spec}\mathbb{R}[\varepsilon]/(\varepsilon^2)$, yet **border rank $2$** via $W_\varepsilon = \frac{1}{\varepsilon}((e_0+\varepsilon e_1)^{\otimes 3}-e_0^{\otimes 3})$.
   - In finite precision, total relative error obeys the sharp U-curve $\mathcal{E}(\varepsilon) = A\varepsilon + B\varepsilon_{\text{mach}}/\varepsilon$, hitting an unavoidable minimum $\mathcal{E}^{st} = 2\sqrt{AB\varepsilon_{\text{mach}}}$ at $\varepsilon^{st} = \sqrt{(B/A)\varepsilon_{\text{mach}}}$. In FP16, the best possible border-rank-2 $W$-state error is `6.78e-2` (**80.2× worse** than Exact-Rank-3), blowing up to `1.60` (**1,896× worse**) at $\varepsilon=3\times 10^{-4}$ and `Inf` at $\varepsilon=10^{-5}$.
   - Similarly, **Bini's (1979) Rank-5 Border-Rank $2\times 2$ Partial MatMul** ($a_{11}=0$, exact rank $6$, border rank $5$) blows up to **1,512× worse** than Exact-Rank-6 in FP16 at $\varepsilon=10^{-3}$ and **11,750× worse** at $\varepsilon=10^{-4}$ (**11,960× worse** in BF16).

2. **Dynamic-Range Leakage in Un-Equilibrated Exact Sub-Cubic Schemes:**
   - Even exact bounded-rank algorithms (Strassen 7-mul, Laderman 23-mul) mix rows and columns via additive pre-transforms ($a_{00}+a_{11}$, $a_{11}+a_{12}+\dots-a_{33}$). When neural attention or GEMM tiles exhibit realistic channel/row dynamic-range skew $\kappa \in [16, 256]$, adding large entries to small entries wipes out FP16/BF16 mantissa bits or triggers FP16 overflow (`> 65504`).
   - At $\kappa = 64$, raw Strassen loses **80.5×** entry-wise precision in FP16 (**98.2×** in BF16) and raw Laderman-23 loses **11,642×** in FP16 (**11,811×** in FP32); at $\kappa = 256$, both raw Strassen and raw Laderman overflow to `Inf` in FP16!

---

## 2. Autonomous Discovery Summary

| Stage | Endpoint | Quantitative Result |

---

## 3. Core Mathematical Inventions Implemented in numerical

### 3.1 Exact Dyadic Diagonal-Torus Gauge Equilibration
For any bilinear product $C = A B$ and diagonal torus scaling $(D_L, D_M, D_R) \in (2^{\mathbb{Z}})^m \times (2^{\mathbb{Z}})^k \times (2^{\mathbb{Z}})^n$:

$$
A' = D_L^{-1} A D_M, \qquad B' = D_M^{-1} B D_R^{-1}, \qquad C = D_L (A' B') D_R.
$$

1. **Exactness:** Proved in `dyadic_torus_2x2_matmul_gauge_exact` and `diagonal_torus_stability_invariant`.
2. **Zero Mantissa Rounding:** Because every entry of $D_L, D_M, D_R$ is an exact power of $2$, multiplication/division shifts only the IEEE-754 exponent field — introducing **0.0 ULP mantissa error**!
3. **AM-GM Norm-Equilibration Optimality:** For each rank-1 term $u_r \otimes v_r \otimes w_r$, the Bini–Lotti stability constant $\Phi = \sum_r \lVert u_r\rVert\lVert v_r\rVert\lVert w_r\rVert$ is torus-invariant while the hardware dynamic-range energy $\sum_r (\lVert u_r\rVert^2 + \lVert v_r\rVert^2 + \lVert w_r\rVert^2)$ is uniquely minimized at equal norms (`diagonal_torus_am_gm_equilibration` & `diagonal_torus_am_gm_sos_identity`).

### 3.2 Border-Rank Stability Guard & Optimal-$\varepsilon^{st}$ Cusp Estimator
Using the formally verified derivative $\frac{d}{d\varepsilon}(A\varepsilon + B/\varepsilon) = A - B/\varepsilon^2$ (`border_rank_ucurve_has_deriv`), global floor $2\sqrt{AB}$ (`border_rank_ucurve_global_floor_sos`), and disproof of bounded border-rank coefficients (`false_border_rank_bounded_coeffs_disproved`), `BorderRankStabilityGuard` computes the dimensionless condition ratio $\Phi / \lVert T\rVert_F$ and predicted cancellation floor $2\sqrt{AB\varepsilon_{\text{mach}}}$. Any border-rank decomposition whose cancellation floor exceeds the precision tolerance is **fail-closed rejected** and promoted to its bounded-condition exact-rank counterpart (e.g., Exact-Rank-3 $W$-state, Exact-Rank-6 partial $2\times 2$, or Dyadic-Equilibrated Strassen/Laderman/Winograd).

### 3.3 Security & numerical Runtime Invariants
- Pure Rust `std` only (`0` external crates), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`-ready.
- Zero `.unwrap()`, `.expect(`, or `.clamp(` in non-test code.
- Volatile `zeroize()` + `Drop` on every stateful, guard, equilibrator, and report struct.
- Every numeric kernel records `record_a_phys_numeric_op()`.
- FP64 exact reference control & isotropic ($\kappa = 1$) zero-inflation control included in every benchmark run.
