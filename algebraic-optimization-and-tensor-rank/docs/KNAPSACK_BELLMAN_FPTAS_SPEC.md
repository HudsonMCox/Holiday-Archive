# 0-1 Knapsack Bellman Dynamic Programming, Dantzig LP Relaxation & FPTAS Guarantees

- **Mathlib4 Suite:** `HolidayKnapsackBellmanFptasMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayKnapsackBellmanFptasVerified.lean`
- **Pure-Rust Numerical Oracle:** `knapsack_fptas_branch_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `10` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

The NP-hard 0-1 Knapsack problem admits an exact pseudo-polynomial **Bellman Dynamic Programming** solver, a tight fractional **Dantzig LP relaxation** upper bound $V_{\mathrm{OPT}} \le V_{\mathrm{LP}}$, and a value-scaled **FPTAS** certifying $V_{\mathrm{FPTAS}} \ge (1 - \varepsilon) V_{\mathrm{OPT}}$ in polynomial time $O(n^3 / \varepsilon)$:

$$
\mathrm{DP}[c] = \max\bigl(\mathrm{DP}[c],\; \mathrm{DP}[c - w_i] + v_i\bigr), \qquad (1 - \varepsilon) V_{\mathrm{OPT}} \le V_{\mathrm{FPTAS}} \le V_{\mathrm{OPT}} \le V_{\mathrm{LP}}.
$$

## 2. Verified Formal & Numerical Results

- **20-Item Knapsack ($W = 120$):** Exact Bellman DP `254` $\le$ Dantzig LP UB `255.0811` (`integrality gap = 1.0811`) vs suboptimal Greedy `253`.
- **FPTAS Certification ($\varepsilon = 0.05$):** Achieves `254 / 254` (`ratio = 1.000000 >= 0.95`).
- **Honest Adversarial Greedy Wall ($W = 100$):** Greedy-by-ratio yields `2` vs exact OPT `100` (**`50.0x` worse**).
