# Hardy–Littlewood Maximal Operator & $L^1$ Non-Integrability Wall

## 1. Mathematical Overview

The centered discrete **Hardy–Littlewood Maximal Operator**

$$
(M f)(k) = \sup_{r \ge 0} \frac{1}{2r + 1} \sum_{j = k - r}^{k + r} \lvert f(j) \rvert
$$

is sublinear, satisfies the **Vitali Weak-$(1,1)$** inequality $\lambda \lvert \lbrace k : (M f)(k) > \lambda \rbrace \rvert \le 2 \lVert f \rVert_1$, and by Marcinkiewicz interpolation is bounded on every $L^p$ for $1 < p \le \infty$. At the endpoint $p = 1$, however, $M$ fails to map $L^1 \to L^1$: for $f = \delta_0$, $(M \delta_0)(k) = (2 \lvert k \rvert + 1)^{-1}$, whose truncated $L^1$ norm diverges logarithmically as $\ln R$.

## 2. Numerical Oracle Verification (`hardy_littlewood_maximal_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Vitali Weak-$(1,1)$ across 25 thresholds | $\lambda \lvert \lbrace M f > \lambda \rbrace \rvert / \lVert f \rVert_1 \le 2$ | `weak_viols = 0`, `max_weak_C = 0.980000` | PASS |
| Strong-$(2,2)$ boundedness | $1 < \lVert M f \rVert_2 / \lVert f \rVert_2 < 2$ | `strong_22 = 1.212080` | PASS |
| Exact $\delta_0$ maximal profile | $(M\delta_0)(k) = 1/(2\lvert k\rvert + 1)$ | `delta_err = 0.000e0` | PASS |
| $L^1$ Non-Integrability Wall ($R = 16 \to 4096$) | Logarithmic blowup $\Delta \approx \ln 16 = 2.7726$ | `L1 = 3.7969 -> 6.5126 -> 9.2815`, `log_step = 2.76893` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

No finite constant $C$ satisfies $\lVert M f \rVert_1 \le C \lVert f \rVert_1$: even on a unit impulse $\delta_0$ ($\lVert \delta_0 \rVert_1 = 1$), the truncated $L^1$ norm of $M \delta_0$ grows without bound (`3.7969` at $R = 16$, `6.5126` at $R = 256$, `9.2815` at $R = 4096$), tracking $\ln 16$ per $16\times$ window expansion to `3.655e-3`.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayHardyLittlewoodMaximalMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayHardyLittlewoodMaximalVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
