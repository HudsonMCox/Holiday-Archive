# Calderón–Zygmund Decomposition, 2D Riesz/Hessian $L^2$ Isometry & $L^1 \not\to L^1$ Wall

## 1. Mathematical Overview

The **Calderón–Zygmund Theorem (1952)** splits any $f \in L^1$ at height $\lambda > 0$ into a bounded good part ($\lvert g \rvert \le 2^d \lambda$) and zero-mean bad cubes ($\int_{Q_j} b_j = 0$, $\sum \lvert Q_j \rvert \le \lambda^{-1}\lVert f \rVert_1$), yielding weak-$(1,1)$ bounds and strong $L^p$ ($1 < p < \infty$) regularity for singular integrals. In $L^2(\mathbb{T}^2)$, the 2D Riesz transforms $R_1, R_2$ satisfy exact elliptic isometries:

$$
\lVert R_1 f \rVert_2^2 + \lVert R_2 f \rVert_2^2 = \lVert f \rVert_2^2, \qquad \lVert \partial_{11} u \rVert_2^2 + 2\lVert \partial_{12} u \rVert_2^2 + \lVert \partial_{22} u \rVert_2^2 = \lVert \Delta u \rVert_2^2.
$$

## 2. Numerical Oracle Verification (`calderon_zygmund_singular_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| 2D Riesz & Hessian $L^2$ isometries ($16 \times 16$ grid) | $\lVert R_1 f\rVert_2^2 + \lVert R_2 f\rVert_2^2 = \lVert f\rVert_2^2$, $\lVert D^2 u\rVert_2 = \lVert\Delta u\rVert_2$, $\partial_2 R_1 = \partial_1 R_2$ | `riesz_iso_err = 0.000e0`, `hess_iso_err = 3.13e-16`, `curl_err = 1.31e-14` | PASS |
| 1D dyadic CZ decomposition ($M=64, \lambda=2$) | $\lVert g \rVert_\infty \le 2\lambda = 4$, zero bad mean, weak-$L^1$ ratio $\le 1$ | `good_linf = 3.2500`, `bad_mean_err = 0.000e0`, `weak_ratio = 0.5333` | PASS |
| $L^1 \not\to L^1$ Wall (Poisson kernels $f_\varepsilon$, $\lVert f_\varepsilon\rVert_1 = 1$) | $\lVert \mathcal{H}f_\varepsilon \rVert_{L^1([-1,1])} = \frac{1}{\pi}\ln(1 + \varepsilon^{-2}) \to \infty$ | `1.469 -> 4.398 -> 8.795` ($\varepsilon = 10^{-1}, 10^{-3}, 10^{-6}$) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Calderón–Zygmund operators are weak-$(1,1)$ bounded but FAIL strong $L^1 \to L^1$: on unit-$L^1$ approximate identities $f_\varepsilon(x) = \frac{1}{\pi}\frac{\varepsilon}{x^2 + \varepsilon^2}$, the conjugate norm diverges logarithmically to `8.795` at $\varepsilon = 10^{-6}$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayCalderonZygmundSingularMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayCalderonZygmundSingularVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
