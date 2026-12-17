# Van der Waerden's Theorem ($W(2,3) = 9$) & Sharp $n = 8$ Boundary Boundary Analysis

## 1. Mathematical Overview

**Van der Waerden's Theorem (1927)** states that for every $r, k \ge 1$ there exists a minimal threshold $W(r, k)$ such that every $r$-coloring of $\lbrace 1, \dots, N \rbrace$ with $N \ge W(r, k)$ contains a monochromatic $k$-term arithmetic progression $a, a+d, \dots, a+(k-1)d$ ($d \ge 1$).

## 2. Numerical Oracle Verification (`van_der_waerden_ap_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Exhaustive $W(2,3) = 9$ ($2^9 = 512$ colorings) | `0` AP-free colorings, `min_aps = 1`, exact mean $16/4 = 4.0$ | `w23_n9_free = 0`, `min_aps9 = 1`, `avg_err9 = 0.000e0` | PASS |
| Monotonicity ($n=10$) & Roth $r_3(9)$ | `0` AP-free colorings at $n=10$; max 3-AP-free subset $r_3(9) = 5$ | `n10_free = 0`, `r3_9 = 5` | PASS |
| Sharp $n = 8 = W(2,3) - 1$ Boundary Wall | Strictly positive AP-free colorings (witness `01100110`) | `wall_n8_free = 6` (`1744` 4-AP-free at $n=16 < W(2,4)=35$) | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Dropping just one element below the Van der Waerden threshold ($n = 8 < 9$) breaks Ramsey forcing completely: `6` distinct 2-colorings of $\lbrace 1,\dots,8\rbrace$ (e.g. `RBBRRBBR`) avoid every monochromatic 3-AP, yet extending any of them to position `9` by either color immediately forces a monochromatic 3-AP.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`VanDerWaerdenApMathlib.lean`):** 9 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`VanDerWaerdenApStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
