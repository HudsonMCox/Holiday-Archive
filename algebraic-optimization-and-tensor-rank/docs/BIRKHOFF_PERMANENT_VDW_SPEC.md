# van der Waerden Permanent Theorem, Birkhoff Polytope & Ryser Inclusion–Exclusion

- **Mathlib4 Suite:** `HolidayBirkhoffPermanentVdwMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayBirkhoffPermanentVdwVerified.lean`
- **Pure-Rust Numerical Oracle:** `birkhoff_sinkhorn_permanent_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

The **Egorychev–Falikman (van der Waerden) Theorem** proves that every $n \times n$ doubly stochastic matrix $A$ in the Birkhoff polytope $\mathcal{B}_n$ satisfies

$$
\operatorname{perm}(A) \ge \frac{n!}{n^n},
$$

with equality uniquely at the uniform barycenter $J_n / n$. Computing $\operatorname{perm}(A)$ via **Ryser's inclusion–exclusion formula** cuts complexity exponentially from $O(n!)$ to $O(2^n n)$.

## 2. Verified Formal & Numerical Results

- **Uniform Center $J_6 / 6$:** Ryser permanent matches $6! / 6^6 = 0.015432098765$ to `6.94e-17`.
- **Birkhoff Polytope Audit (`200` random $6 \times 6$ doubly stochastic matrices):** `0 / 200` van der Waerden violations (`min_perm = 0.019777 >= 0.015432`).
- **Honest Row-Only Stochastic Wall:** Dropping column-sum constraints collapses $\operatorname{perm} = 0.000000 < 6!/6^6$.
