# Perron-Frobenius Markov Mixing, Dobrushin Contraction, PageRank & Periodic Wall

## 1. Domain & Governing Mathematics

For any row-stochastic Markov transition kernel $P$, the Dobrushin ergodicity coefficient

$$
\tau_1(P) = \max_{i, j} \frac{1}{2} \lVert P_{i, \cdot} - P_{j, \cdot} \rVert_1 \in [0, 1]
$$

strictly contracts total-variation distance at every step: $\lVert \mu P - \nu P \rVert_{\mathrm{TV}} \le \tau_1(P) \lVert \mu - \nu \rVert_{\mathrm{TV}}$. Google's PageRank teleportation damping

$$
G = \alpha P + (1 - \alpha) \frac{1}{N} \mathbf{1}\mathbf{1}^\top \qquad (\alpha = 0.85)
$$

guarantees positivity (Perron-Frobenius primitivity) and $\tau_1(G) \le \alpha = 0.85$, forcing geometric convergence to a unique stationary distribution $\pi G = \pi$. For reversible chains such as the lazy Ehrenfest urn, detailed balance $\pi_i P_{ij} = \pi_j P_{ji}$ immediately implies stationarity. Conversely, an undamped bipartite 2-cycle has eigenvalue $\lambda_2 = -1$ and $\tau_1 = 1$, preventing mixing forever.

## 2. Pure-Rust Numerical Oracle & Honest Periodic 2-Cycle Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| PageRank Damped Chain ($\alpha = 0.85, N = 6$) | $\tau_1(G)$, Dobrushin violations, 120-step TV | $\tau_1 = 0.8500$, $0 / 120$ violations, TV $= 0.00 \times 10^0$, stat res $= 0.00 \times 10^0$ |
| Lazy Ehrenfest Reversible Chain ($N = 5$) | Detailed balance $\max \lvert \pi_i P_{ij} - \pi_j P_{ji} \rvert$ | $0.00 \times 10^0$ exact against $\mathrm{Binomial}(4, 1/2)$ |
| Honest Periodic 2-Cycle Wall ($\lambda_2 = -1$) | Total-variation distance after $1{,}000$ steps | $\mathrm{TV} = 1.000000$ (never mixes!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayMarkovPerronPagerankMaster.lean`):** Machine-checked proofs of Dobrushin strict contraction, PageRank row-sum preservation and spectral gap $1 - \alpha = 0.15$, complete Ehrenfest detailed balance, reversibility-implies-stationarity, and periodic-wall refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayMarkovPerronPagerankVerified.lean`):** Kernel-checked integer Markov & reversibility theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
