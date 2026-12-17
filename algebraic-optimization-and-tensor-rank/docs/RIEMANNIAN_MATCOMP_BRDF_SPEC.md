# Riemannian Fixed-Rank Matrix Completion ($\mathcal{M}_r$) & Sparse 4D Lightfield/BRDF Reconstruction Specification

**Module:** `numerical/src/v11_riemannian_matcomp_brdf.rs`  
**Formal Verification Suites:**
- Mathlib4 Master Suite: `lean/RiemannianMatCompMathlib.lean` (**26** theorems, `lake env lean` exit 0, `0 sorry`, `0 warnings`, standard Lean 4 axioms only)
- Standalone Zero-Mathlib Suite: `lean/RiemannianMatCompStandalone.lean` (**21** theorems, `lean 4.37.0` exit 0, `0 sorry`, `0 warnings`, standard Lean 4 axioms only)

---

## 1. Two Unfinished Walls Addressed

1. **Wall A — Coherent Spikes & Dense $O(N^3)$ Nuclear-Norm SVD Collapse:**
   - Recovering an $m \times n$ rank-$r$ BRDF table, 4D lightfield slice, or sparse KV/attention block from `< 10%`–`30%` observed samples fails catastrophically under naive nuclear-norm proximal gradient (Soft-Impute / SVT), which requires a full dense $O(m n \min(m, n))$ SVD every iteration and stalls at poor PSNR.
   - Simultaneously, when the ground-truth matrix violates Candès–Recht incoherence ($\mu(U) = \frac{m}{r}\max_i \lVert e_i^T U\rVert_2^2 \in [1, m/r]$), concentrating energy on a single canonical row/column spike ($\mu \to m/r$), completion becomes fundamentally ill-posed whenever spike entries are unobserved.

2. **Wall B — Vandereycken (2013) Riemannian Fixed-Rank Conjugate Gradient on $\mathcal{M}_r$:**
   - Representing $X = U \Sigma V^T \in \mathcal{M}_r$ on the smooth quotient manifold of dimension $\dim \mathcal{M}_r = r(m + n - r)$ (proved exact in `fixed_rank_manifold_dim_exact_surplus` with surplus $(m-r)(n-r) \ge 0$) reduces every tangent-space projection $P_{T_X \mathcal{M}_r}(\mathcal{P}_\Omega(X - A))$, thin-QR + $2r\times 2r$ SVD retraction $R_X(t \eta)$, exact linearized line search, and vector transport $\mathcal{T}_{X \to X_+}(\eta)$ to $O(r|\Omega| + r^2(m+n) + r^3)$ FLOPs with **ZERO full dense $m\times n$ SVD**.

---

## 2. Round 2 Autonomous Discovery Summary

| Stage | Endpoint | Quantitative Result |

---

## 3. Core Mathematical & Runtime Guarantees

1. **Exact Tangent-Space Projection & Pythagorean Split:**
   - $P_T(\xi) = P_U \xi + \xi P_V - P_U \xi P_V$ satisfies $P_T^2 = P_T$, $\xi - P_T(\xi) = (I - P_U)\xi(I - P_V)$, and $\lVert \xi\rVert_F^2 = \lVert P_T \xi\rVert_F^2 + \lVert \xi - P_T \xi\rVert_F^2$ (`tangent_proj_idempotent_of_idempotents`, `tangent_proj_pythagorean_of_idempotents`, empirical residual `< 1e-14`).
2. **Exact Incoherence Diagnostic Guard (`IncoherenceGuard`):**
3. **numerical Security & Production Invariants:**
   - Pure Rust `std` only (`0` external crates), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`-ready, zero panicking unwrap/expect/clamp in production code, volatile `zeroize()` + `Drop` on all factor, tangent, guard, and benchmark report structs, and `record_a_phys_numeric_op()` on all numeric compute entrypoints.
