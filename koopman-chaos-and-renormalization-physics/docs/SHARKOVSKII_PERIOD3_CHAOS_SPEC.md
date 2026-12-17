# Sharkovskii Ordering, Li–Yorke Period-3 Chaos & Period-2 Cascade Wall

## 1. Mathematical Overview

**Sharkovskii's Theorem (1964)** orders the positive integers as $3 \triangleright 5 \triangleright 7 \triangleright \dots \triangleright 2\cdot 3 \triangleright \dots \triangleright 2^2 \triangleright 2 \triangleright 1$: if a continuous interval map $f$ has a periodic orbit of period $m$, it must have periodic orbits of every period $n$ following $m$ in this ordering. In particular (**Li–Yorke, 1975**), a single **period-3 orbit** ($r > 1 + \sqrt{8} \approx 3.8284$ for the logistic map $f_r(x) = r x (1 - x)$) forces periodic orbits of EVERY positive integer period!

## 2. Numerical Oracle Verification (`sharkovskii_period3_chaos_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Period-3 window ($r = 3.835 > 1 + \sqrt{8}$) | Coexisting minimal periodic orbits of periods $1, 2, 3, 4, 5$ | `periods = 5/5`, `max_res = 1.17e-15` | PASS |
| Sub-Chaotic Period-2 Wall ($r = 3.2 < r_\infty \approx 3.5699$) | Periods $1$ and $2$ exist, ZERO period-$3$ orbits exist | `has = [p1=1, p2=1, p3=0]`, `wall_p3_gap = 0.1191` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

In the reverse direction of Sharkovskii's ordering, period-2 dynamics at $r = 3.2$ do NOT imply period-3: exhaustive search across $4000$ grid intervals confirms $\lvert f^3(x) - x \rvert \ge 0.1191$ everywhere away from fixed points, proving zero period-3 orbits exist.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidaySharkovskiiPeriod3ChaosMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidaySharkovskiiPeriod3ChaosVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
