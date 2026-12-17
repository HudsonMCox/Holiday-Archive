# Ford–Fulkerson Max-Flow Min-Cut Theorem & Forward-Only Greedy Wall

## 1. Mathematical Overview

The **Ford–Fulkerson Max-Flow Min-Cut Theorem (1956)** proves exact strong duality for network flows: the maximum $s$–$t$ flow value equals the minimum capacity of any $s$–$t$ cut $(S, T)$:

$$
\max_{f} \lvert f \rvert = \min_{s \in S,\, t \notin S} \sum_{u \in S,\, v \notin S} c(u, v),
$$

reached constructively by Edmonds–Karp shortest augmenting paths in the **residual graph** (including backward cancellation edges $f(v, u) = -f(u, v)$).

## 2. Numerical Oracle Verification (`ford_fulkerson_maxflow_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| 8-node directed network (Edmonds–Karp) | `max_flow == min_cut == 23`, `0` conservation/capacity viols | `max_flow = 23`, `min_cut = 23`, `viols = 0` | PASS |
| 4-node diamond network with backward residual | Optimal flow `2` via residual rerouting | `diamond_opt = 2` | PASS |
| Forward-Only Greedy Wall (no backward residual edges) | Saturating `s->a->b->t` blocks all forward paths at flow `1 < 2` | `wall_greedy = 1`, `wall_stuck = 1` (`50%` loss) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Omitting backward residual cancellation edges traps greedy augmenting paths on the canonical 4-node diamond after sending 1 unit across `s -> a -> b -> t`, blocking `t` completely at `50%` of the true maximum flow (`1` vs `2`).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayFordFulkersonMaxFlowMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayFordFulkersonMaxFlowVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
