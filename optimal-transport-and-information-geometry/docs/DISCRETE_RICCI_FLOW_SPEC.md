# Discrete Metric Curvature & Combinatorial Ricci Flow

**Module:** `src/v11_discrete_ricci_flow.rs`  
**Formal Proofs:**
- Mathlib4 Master (`lake env lean`, 18 theorems, `0 sorry`, `0 warnings`, clean axioms): `lean/DiscreteRicciFlowMathlib.lean`
- Standalone Zero-Mathlib (`lean` 4.37.0, 16 theorems + 3 verified SOS certificates = 19 declarations, `0 sorry`, `0 warnings`, clean axioms): `lean/DiscreteRicciFlowStandalone.lean`

---

## 1. Mathematical Walls Broken

### Wall A — Negative-Curvature Over-Squashing Bottlenecks in Attention & Routing Graphs
In long-context attention graphs, GNNs, and sparse community routing topologies, exponentially many paths squeeze through narrow bridges with strictly negative **Ollivier–Ricci optimal-transport curvature**:

$$
\kappa_{\mathrm{OR}}(u, v) = 1 - \frac{W_1(\mu_u, \mu_v)}{d(u, v)} < 0.
$$

Standard degree-only heuristics are structurally blind to negative-curvature bridges when peripheral low-degree vertices exist inside communities.

### Wall B — Voronoi-Cut Ollivier–Ricci Surgery, Unsupervised Ricci Flow & 2D Simplicial Forman–Ricci Mesh Safety
1. **Exact Integer Min-Cost Flow $W_1$:** Computes exact bipartite 1-Wasserstein distances on neighborhood measures $\mu_u, \mu_v$ with zero LP floating-point drift, reproducing exact analytical curvatures:
   - Complete graph $K_n$: $\kappa_{\mathrm{OR}}(e) = \frac{n-2}{n-1} > 0$ (`0.800000` on $K_6$)
   - Flat 2D Torus $\mathbb{Z}^2$: $\kappa_{\mathrm{OR}}(e) = 0$ (`max |kappa| = 0.000e0`)
   - Trees ($d_u, d_v \ge 3$): $\kappa_{\mathrm{OR}}(e) = -2\left(1 - \frac{1}{d_u} - \frac{1}{d_v}\right) < 0$ (`-1.200000` at $d=5$)
2. **Voronoi-Cut Ollivier–Ricci Over-Squashing Surgery:** Given the most negatively curved edge $(u, v)$ with $\kappa_{\mathrm{OR}}(u, v) < 0$, partitions the graph across the bridge's exact BFS Voronoi cut $L = \lbrace w : d(w, u) < d(w, v)\rbrace$, $R = \lbrace w : d(w, v) < d(w, u)\rbrace$ and inserts vertex-disjoint, degree-supported cross-cut shortcuts maximizing geodesic contraction $d(a, b)$ — lifting the normalized Laplacian Fiedler spectral gap $\lambda_2$ far above both random and degree-only rewiring while remaining **strictly inactive (`0` edits)** on flat zero-curvature grids.
3. **Discrete Ollivier–Ricci Flow Community Surgery:** Iterates $w_{uv}^{(t+1)} = (1 - \eta \kappa_{\mathrm{OR}}^{(t)}(u, v)) w_{uv}^{(t)}$ (mean-normalized), stretching negative-curvature bridges and shrinking positive-curvature cliques to separate communities cleanly with zero supervision.
4. **2D Simplicial Forman–Ricci Curvature & Discrete Gauss–Bonnet Mesh Guard:** Computes exact $O(1)$-per-edge $F_{2\mathrm{D}}(e) = 4 - d_u - d_v + 3 t_e$, verifies closed-surface Discrete Gauss–Bonnet $\sum_v (6 - d_v) = 6 \chi$, and gates 3D mesh/BVH edge collapses on the combinatorial Link Condition plus $F_{2\mathrm{D}}(e) \ge 0$ so negative-curvature hyperbolic handles/saddles cannot be pinched.

---

## 2. Autonomous Mathematical Summary

| formal Engine / Endpoint | Configuration & Task | Verified Outcome |

### Live Mode 1 Integer $LDL^T$ SOS Certificates (`err = 0.0`)
1. `sos_cert_rewired_laplacian_fiedler_10x10`: `dim = 10`, `scale_m = 11091200426423076960`, `n_sos_terms = 10` (Curvature-Rewired Graph Laplacian Fiedler Coercivity)
2. `sos_cert_bakry_emery_lichnerowicz_8x8`: `dim = 8`, `scale_m = 15837172304636414160`, `n_sos_terms = 8` (Discrete Bakry–Émery / Ollivier–Lichnerowicz Curvature-Dimension Gram)
3. `sos_cert_forman_ricci_bochner_6x6`: `dim = 6`, `scale_m = 186768120`, `n_sos_terms = 6` (2D Simplicial Forman–Ricci Bochner–Weitzenböck Gram)

---

## 3. Dual Lean 4 Formal Verification Summary

Both suites compile with **exit code 0, `0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`**, and strictly standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound` — zero `sorryAx`):

| Suite | File | Declarations | Key Verified Theorems |
| :--- | :--- | :---: | :--- |
| Mathlib4 Master (`lake env lean`) | `DiscreteRicciFlowMathlib.lean` | **18** | Exact $K_n$ curvature & positivity; exact tree curvature & $d \ge 3$ strict negativity; kernel-verified disproof of non-negative tree curvature; flat path zero curvature; exact Jost–Liu triangle formula & strict triangle lift; Ollivier–Lichnerowicz spectral-gap Rayleigh bound; Bonnet–Myers diameter identity & monotonicity; analytic `HasDerivAt` continuous Ricci-flow exponential derivative; discrete Ricci-flow bridge-stretching vs clique-shrinking surgery; weighted triangle Laplacian quadratic positivity; 2D Forman–Ricci Bochner identity & canonical sphere-vs-saddle signs; Discrete Gauss–Bonnet $6V - 2E = 6\chi$ |
| Standalone Zero-Mathlib (`lean` 4.37.0) | `DiscreteRicciFlowStandalone.lean` | **19** | 16 exact integer counterparts + canonical surface Gauss–Bonnet & barbell $m=8$ bridge-vs-clique curvature gap + all 3 verified `10x10`, `8x8`, `6x6` SOS certificates |

---

## 4. Rust `-O` Benchmarks (`v11_discrete_ricci_flow.rs`)

Compiled with `rustc --edition 2021 -O --test` under `#![deny(warnings)]` and `#![forbid(unsafe_code)]` (3/3 unit tests PASS, `0` panicking `unwrap`/`expect`/`clamp` calls in non-test code, volatile `zeroize()` + `Drop` on all 6 structs):

### 4.1 Over-Squashing Rewiring Head-to-Head (`budget = 4`, normalized Laplacian Fiedler $\lambda_2$)

| Benchmark Graph | Base $\lambda_2$ | Degree-Only $\lambda_2$ | Random (16-seed avg) $\lambda_2$ | **Ollivier–Ricci Surgery $\lambda_2$** | Gain vs Base | Gain vs Random | Gain vs Degree |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **24-Node Sparse 3-Community Attention/Routing Graph** | `0.021693` | `0.024502` | `0.070608` | **`0.100792`** | **`4.65x`** | **`1.43x`** | **`4.11x`** |
| **16-Node Barbell ($K_8 - K_8$ Bridge)** (`min_kap: -1.500 -> -0.500`) | `0.028824` | `0.150172` | `0.138643` | **`0.150172`** | **`5.21x`** | **`1.08x`** | `1.00x` (tied: every non-edge crosses cut) |
| **Flat 2D Torus $\mathbb{Z}_4 \times \mathbb{Z}_4$ Control** | — | — | — | **`0` edges added** (`max \|kappa\| = 0.000e0`) | — | — | Zero false-positive rewiring |

*note:* On a complete 2-clique barbell, every non-edge already crosses the bridge cut, so degree-only rewiring accidentally ties curvature rewiring (`0.150172`); on realistic sparse multi-community routing graphs with low-degree internal vertices, degree-only heuristics collapse (`0.024502`), whereas Voronoi-Cut Ollivier–Ricci surgery cleanly dominates both degree-only (`4.11x`) and random (`1.43x`) rewiring in `8.98 ms`.

### 4.2 Unsupervised Discrete Ollivier–Ricci Flow Community Surgery ($K_6 - K_6$ Barbell, 12 iters, $\eta = 0.20$)
- Bridge weight `(5, 6)`: `1.0000 -> 7.3150` (**`+631.5%`** stretch)
- Clique weight `(0, 1)`: `1.0000 -> 0.4383` (**`-56.2%`** shrink)
- **Unsupervised Bridge-to-Clique Separation Ratio: `16.69x`**

### 4.3 2D Simplicial Forman–Ricci Curvature & Discrete Gauss–Bonnet Mesh Verification
- **Tetrahedron:** $\chi = 2$, $F_{2\mathrm{D}} = +4$, Gauss–Bonnet exact (`12 == 12`)
- **Octahedron:** $\chi = 2$, $F_{2\mathrm{D}} = +2$, Gauss–Bonnet exact (`12 == 12`), interior edge collapse safe (`true`)
- **Flat Triangulated Torus ($4 \times 4$):** $\chi = 0$, $\sum_v (6 - d_v) = 0 = 6\chi$, Gauss–Bonnet exact
- **Hyperbolic Saddle Patch ($d_u = d_v = 7, t_e = 2$):** $F_{2\mathrm{D}} = -4$, topology-safe collapse guard **blocks pinch (`false`)**
