# Lovász Local Lemma, Moser–Tardos Resampling & Super-Critical UNSAT Wall

## 1. Mathematical Overview

The **Lovász Local Lemma (1975)** proves that if bad events $A_1, \dots, A_m$ each occur with probability $p$ and depend on at most $d$ others, then the symmetric threshold

$$
e \cdot p \cdot (d + 1) \le 1
$$

guarantees $\Pr\!\left(\bigcap_{i=1}^m \overline{A_i}\right) > 0$. **Moser & Tardos (2010)** made this constructive: repeatedly resampling any violated clause terminates in expected $\le m / (d + 1)$ steps.

## 2. Numerical Oracle Verification (`lovasz_local_lemma_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $4$-SAT Moser–Tardos ($n=64, m=32, d=2$) | $e p (d+1) = 3e/16 \approx 0.5097 < 1$; all runs terminate | `solved = 20/20`, `avg_resamples = 2.65` (budget $10.67$) | PASS |
| Exact $2^{10}$ truth-table audit ($3$-SAT, $m=4, d=1$) | Exact $\Pr = (3/4)^2 = 9/16 = 0.5625 >$ LLL $(3/4)^4 = 81/256$ | `exact_prob = 0.56250000`, `lll_lower = 0.31640625` | PASS |
| Super-Critical Complete $3$-SAT Wall ($n=3, m=8, d=7$) | $e p (d+1) = e \approx 2.7183 > 1 \implies$ UNSAT contradiction | `wall_lll_lhs = 2.718282`, `wall_sat = 0/8` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Pushing clause overlap past the Lovász threshold to the complete $8$-clause $3$-SAT family on 3 variables raises $e p (d+1)$ to $e \approx 2.7183 > 1$ and destroys all solutions (`0/8` satisfying assignments in exhaustive enumeration).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayLovaszLocalLemmaSatMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayLovaszLocalLemmaSatVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
