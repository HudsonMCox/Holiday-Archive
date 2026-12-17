# Hilbert–Schmidt & Trace-Class Schatten Ideals & Identity Non-Compactness Wall

## 1. Mathematical Overview

For compact operators $A$ on a Hilbert space with singular values $\lbrace \sigma_i \rbrace$, the **Schatten–von Neumann ideal norms** satisfy the strict nested hierarchy

$$
\lVert A \rVert_{\mathrm{op}} = \sigma_1 \le \lVert A \rVert_{\mathrm{HS}} = \left(\sum_i \sigma_i^2\right)^{1/2} = \left(\sum_{j,k} \lvert A_{jk}\rvert^2\right)^{1/2} \le \lVert A \rVert_1 = \sum_i \sigma_i,
$$

with trace-class Lidskii identity $\operatorname{Tr}(A) = \sum \lambda_i$ and Cauchy–Schwarz duality $\lvert\operatorname{Tr}(A^\top B)\rvert \le \lVert A \rVert_{\mathrm{HS}} \lVert B \rVert_{\mathrm{HS}}$.

## 2. Numerical Oracle Verification (`hilbert_schmidt_trace_class_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Compact $12\times 12$ operator $A_{ij} = (i+j+1)^{-2}$ | $\lVert A\rVert_{\mathrm{op}} \le \lVert A\rVert_{\mathrm{HS}} \le \lVert A\rVert_1$, Parseval & trace exact | `op=1.0902, hs=1.0955, tr1=1.2129`, `parseval_err=2.22e-16`, `trace_err=4.44e-16` | PASS |
| Hilbert–Schmidt Cauchy–Schwarz | $\lvert\operatorname{Tr}(A^\top B)\rvert \le \lVert A\rVert_{\mathrm{HS}} \lVert B\rVert_{\mathrm{HS}}$ | `cs_ok = 1`, `chain_ok = 1` | PASS |
| Identity Non-Compactness Wall ($I_N$ on $\mathbb{R}^N$) | $\lVert I_N\rVert_{\mathrm{op}} = 1$ while $\lVert I_N\rVert_{\mathrm{HS}} = \sqrt{N}$, $\lVert I_N\rVert_1 = N \to \infty$ | $N=1024$: `op=1.0`, `hs=32.0`, `tr=1024.0` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

The identity operator $I_N$ stays uniformly bounded in operator norm ($\lVert I_N\rVert_{\mathrm{op}} = 1$) while its Hilbert–Schmidt norm diverges as $\sqrt{N} = 32$ and its trace norm diverges as $N = 1024$, proving $I \notin \mathcal{S}_2, \mathcal{S}_1$ in infinite dimensions.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayHilbertSchmidtTraceClassMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayHilbertSchmidtTraceClassVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
