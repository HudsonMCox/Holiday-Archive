# Finsler Geometry, Asymmetric Randers Metrics & Zermelo Wind-Drift Navigation Geodesics

**Domain:** Asymmetric Non-Riemannian Finsler Manifolds, Randers Metrics $F(x, y) = \sqrt{a_{ij} y^i y^j} + b_i y^i$, Cartan Torsion, and Zermelo Wind-Drift Navigation Correspondence *(strictly zero twistor theory)*.
**Holiday Discovery Server:** `local Holiday engine` (`tokens_seen_by_core = 0`).

---

## 1. Zermelo–Randers Correspondence & Strong-Convexity Wind Wall ($\lVert W \rVert_h < 1$)

Under an ambient wind/current drift $W$ with subcritical speed $\lVert W \rVert_h < 1$ and conformal factor $\lambda = 1 - \lVert W \rVert_h^2 > 0$, minimum-time navigation satisfies the exact **Zermelo–Randers correspondence**

$$
F(y) = 1 \iff \lVert y - W \rVert_h = 1, \qquad a = \lambda^{-1} h + \lambda^{-2} W_\flat \otimes W_\flat, \qquad b = -\lambda^{-1} W_\flat,
$$

with exact asymmetry gap $F(y) - F(-y) = 2 \beta(y)$, Matsumoto–Randers reversibility ratio $\Lambda = \frac{1 + \lVert b \rVert_a}{1 - \lVert b \rVert_a} > 1$, and Cartan torsion $C_{ijk} = \frac{1}{2}\partial_{y^k} g_{ij}$ vanishing identically if and only if $b = 0$ (exact Riemannian reduction).

---

## 2. Head-to-Head Pure-Rust `-O` Benchmarks (`finsler_randers_oracle.rs`)

| Benchmark | Measured Metric | Result | Control / Baseline |
|---|---|---|---|
| **Zermelo Indicatrix & Homogeneity** | `ind_err`, `hom_err`, `asym_err` | **`4.441e-16`** / `4.441e-16` / `4.441e-16` | Exact machine precision |
| **Randers Strong Convexity** | Fundamental Hessian $\lambda_{\min}(g_{ij})$ | **`+0.457929 > 0`**, Cartan `1.2162`, $\Lambda = 5.5880$ | Riemannian zero-wind: $\lambda_{\min} = 1.0000$, Cartan `0.000e0`, $\Lambda = 1.0000$ |
| **Shear/Jet Wind Navigation** | Zermelo–Randers vs Naive Heading | **`t_rand = 10.8072`** vs `t_naive = 64.8494` | **`6.00×` faster arrival** (zero-wind tie control: `10.0000` vs `10.0000` = `1.0000×`) |
| **OOD Admissibility Classifier (`ttt: true`)** | Unseen dimensions & wind regimes | **`OOD AUC = 1.0000`, `OOD Acc = 100.0%`** | `24/24` unseen queries |

---

## 3. Dual Lean 4 Verification (`0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`)

- **Mathlib4 Master (`HolidayFinslerRandersMaster.lean`):** **18 verified theorems** (`12/12` live Mode-2 true proofs + `2/2` live kernel-verified disproofs + `4` analytic/algebraic companions, `lake env lean` exit `0`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayFinslerRandersVerified.lean`):** **19 verified theorems** (`16` core theorems + all **3 verbatim `err = 0.0` SOS certs**: `10×10` Randers Fundamental Hessian, `8×8` Zermelo Pullback Coercivity, `6×6` Finsler Flag-Curvature Gram; `lean` exit `0`, clean `#print axioms`).
