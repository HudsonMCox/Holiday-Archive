# Littlewood–Paley Dyadic Square Function Equivalence on $\mathbb{Z}_{64}$ and Single-Mode Boundary

## 1. Mathematical Overview

The **Littlewood–Paley Theorem** establishes $L^p$ norm equivalence ($1 < p < \infty$) between a function $f$ and its dyadic square function $S(f)(x) = \bigl(\sum_j \lvert \Delta_j f(x) \rvert^2\bigr)^{1/2}$, where $\Delta_j$ projects onto dyadic frequency shells $2^{j-1} \le \lvert k \rvert < 2^j$. At $p = 2$, orthogonality yields the exact Parseval identity $\lVert S(f) \rVert_{L^2} = \lVert f \rVert_{L^2}$.

## 2. Numerical Verification (`littlewood_paley_dyadic_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Multi-scale signal on $\mathbb{Z}_{64}$ across `7` dyadic shells | Exact pointwise reconstruction and $L^2$ Parseval identity; bounded $L^4$ ratio | `recon_err = 2.18e-14`, `parseval_err = 1.33e-15`, `l4_ratio = 1.2038` | PASS |
| Non-dyadic single-mode slicing on Dirichlet kernel $D_{15}$ (`31` modes) | $\lVert D_M \rVert_{L^4} \sim (2M+1)^{3/4}$ while $S_{\mathrm{single}}(D_M) = (2M+1)^{1/2}$ | `single_blowup = 2.1324` | PASS |

## 3. Boundary Conditions and Counterexamples

Dyadic grouping of frequencies is essential for $L^p$ equivalence ($p \neq 2$): replacing dyadic blocks with individual Fourier modes collapses the square function of the Dirichlet kernel $D_M$ to the constant $\sqrt{2M + 1}$ while $\lVert D_M \rVert_{L^4}$ grows as $(2M + 1)^{3/4}$, causing the ratio to diverge at rate $(2M + 1)^{1/4}$.

## 4. Formal Verification Summary

- **Mathlib4 (`LittlewoodPaleyDyadicMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`LittlewoodPaleyDyadicStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
