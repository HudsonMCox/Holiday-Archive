# Kadison–Singer / Anderson–MSS Matrix Paving Theorem

## 1. Mathematical Overview

By Anderson's equivalence and the **Marcus–Spielman–Srivastava (2013)** resolution of the **Kadison–Singer Problem**, every zero-diagonal Hermitian matrix $A$ with $\lVert A \rVert_{\mathrm{op}} \le 1$ admits a $k$-paving $\sum_{j=1}^k P_j = I$ compressing every diagonal block to $\max_j \lVert P_j A P_j \rVert_{\mathrm{op}} \le \varepsilon < 1$ with $\varepsilon$ independent of ambient dimension.

## 2. Numerical Verification (`kadison_singer_paving_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Hollow symmetric $(J_8 - I_8)/7$ | 2-paving norm $3/7$, 4-paving norm $1/7$ (`7.00x` compression) | `p2_err = 5.55e-17`, `p4_err = 2.78e-17`, `comp4 = 7.00x` | PASS |
| Hollow normalized Walsh–Hadamard $H_0$ ($8\times 8$) | 4-paving compresses operator norm from $1.0$ to $1/\sqrt{13}$ | `h0_p4 = 0.277350` | PASS |
| Non-zero-diagonal identity $I_8$ | Every non-empty block satisfies $\lVert P_j I_8 P_j \rVert_{\mathrm{op}} = 1$ | `wall_p4 = 1.000000`, `wall_p8 = 1.000000` | PASS |

## 3. Boundary Conditions and Counterexamples

The zero-diagonal hypothesis is strictly necessary: for $A = I_8$ ($\lVert I_8 \rVert_{\mathrm{op}} = 1$), every principal submatrix $P_j I_8 P_j$ retains unit operator norm for any partition size $k \le 8$.

## 4. Formal Verification Summary

- **Mathlib4 (`KadisonSingerPavingMathlib.lean`):** 9 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`KadisonSingerPavingStandalone.lean`):** 8 machine-checked theorems (including verified SOS Gram certificates).
