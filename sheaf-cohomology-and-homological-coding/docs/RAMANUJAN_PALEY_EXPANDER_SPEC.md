# Paley Ramanujan Expanders, Alon–Boppana Barrier & Expander Mixing Lemma

- **Mathlib4 Suite:** `HolidayRamanujanPaleyExpanderMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayRamanujanPaleyExpanderVerified.lean`
- **Pure-Rust Numerical Oracle:** `ramanujan_lps_expander_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `10` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

By the **Alon–Boppana Theorem**, any infinite family of $d$-regular graphs has second largest eigenvalue $\lambda \ge 2\sqrt{d - 1} - o(1)$. Graphs meeting $\lambda \le 2\sqrt{d - 1}$ are optimal **Ramanujan expanders**, guaranteeing pseudorandom edge uniformity via the **Expander Mixing Lemma**:

$$
\left\lvert e(S, T) - \frac{d}{n} \lvert S \rvert \lvert T \rvert \right\rvert \le \lambda \sqrt{\lvert S \rvert \lvert T \rvert}.
$$

## 2. Verified Formal & Numerical Results

- **Paley Ramanujan Graph $P(29)$ ($d = 14$):** Nontrivial eigenvalue $\lambda = (1 + \sqrt{29})/2 = 3.1925824036$ (`err = 1.33e-15`) strictly below $2\sqrt{13} = 7.211103$.
- **Expander Mixing Lemma (`144` subset pairs):** `0` violations (`max ratio = 0.3727 <= 1.0`).
- **Honest Barbell Bottleneck Wall (two $K_{15}$ + 1 bridge):** Spectral gap collapses to `0.1338` vs Paley `10.8074` (**`80.8x` worse**).
