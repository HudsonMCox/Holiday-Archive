# Lax–Milgram Coercive Non-Symmetric FEM & Indefinite Helmholtz Wall

## 1. Mathematical Overview

The **Lax–Milgram Theorem** guarantees existence and uniqueness of weak solutions $a(u, v) = \langle f, v \rangle$ for **non-symmetric** bounded coercive bilinear forms ($a(v, v) \ge \alpha \lVert v \rVert^2 > 0$), while **Céa's Lemma** certifies quasi-optimality $\lVert u - u_h \rVert_1 \le (M/\alpha)\inf_{v_h} \lVert u - v_h \rVert_1$. For the advection-diffusion BVP $-\nu u'' + b u' + c u = f$ with homogeneous Dirichlet conditions, integration by parts forces $\int_0^1 b u' u\,dx = 0$, preserving coercivity $\alpha = \nu \pi^2 + c > 0$.

## 2. Numerical Oracle Verification (`lax_milgram_coercive_pde_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Non-symmetric P1 FEM ($\nu=1, b=3, c=2$) | Galerkin orthogonality & $O(h^2)$ $L^2$ convergence ($4.00\times$) | `res64 = 5.81e-14`, `err32 = 1.69e-4 -> err64 = 4.24e-5` (`ratio = 3.9981`) | PASS |
| Indefinite Helmholtz Resonance Wall ($c = -\pi^2$) | Coercivity collapses ($\alpha = 0$); $O(N^2)$ divergence on mesh refinement | `wall_helm32 = 126.2 -> wall_helm64 = 504.7` (`3.999x` blowup) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Shifting reaction to the first Dirichlet eigenvalue $c = -\pi^2$ destroys coercivity ($\alpha = \pi^2 - \pi^2 = 0$): refining the mesh from $N = 32$ to $N = 64$ does not converge — instead the discrete FEM solution blows up by `3.999x` (`126.2 -> 504.7`) along the resonant kernel $\sin(\pi x)$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayLaxMilgramCoercivePdeMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayLaxMilgramCoercivePdeVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
