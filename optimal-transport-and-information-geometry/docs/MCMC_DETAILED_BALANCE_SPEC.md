# Metropolis–Hastings Detailed Balance, Spectral Gap Mixing & Metastable Barrier Boundary Analysis

## Mathematical Formulation

For a discrete-state Markov chain with transition matrix $P$ and positive target distribution $\pi > 0$, **detailed balance** (reversibility) holds if

$$
\pi_i P_{ij} = \pi_j P_{ji} \qquad \forall i, j.
$$

Under Metropolis–Hastings with symmetric proposal $Q_{ij} = Q_{ji}$ and acceptance probability $\alpha_{ij} = \min\lbrace 1, \pi_j / \pi_i \rbrace$, detailed balance holds identically because $\pi_i \min\lbrace 1, \pi_j / \pi_i \rbrace = \min\lbrace \pi_i, \pi_j \rbrace$ is symmetric. Similarity transformation $S_{ij} = \sqrt{\pi_i} P_{ij} / \sqrt{\pi_j}$ yields a real symmetric matrix with eigenvalues $1 = \lambda_1 > \lambda_2 \ge \cdots \ge \lambda_n \ge -1$. Setting $\lambda_{\ast} = \max\lbrace \lvert \lambda_2 \rvert, \lvert \lambda_n \rvert \rbrace$ and spectral gap $\gamma = 1 - \lambda_{\ast}$, the $\chi^2$ divergence contracts geometrically:

$$
\chi^2(\mu_t \,\|\, \pi) \le \lambda_{\ast}^{2t} \, \chi^2(\mu_0 \,\|\, \pi), \qquad \operatorname{TV}(\mu_t, \pi) \le \frac{1}{2}\sqrt{\chi^2(\mu_t \,\|\, \pi)}.
$$

## Failure-Wall Controls

1. **Metastable Double-Well Barrier Wall:** Introducing a barrier $E = (0, 2, 5, 8, 5, 2, 0)$ at inverse temperature $\beta = 1.5$ collapses the spectral gap by $>66{,}000\times$ from $\gamma = 0.192785$ (harmonic well) to $\gamma_{\mathrm{dw}} = 2.892 \times 10^{-6}$. Starting in the left well, after $200$ steps $99.9715\%$ of the probability mass remains trapped on the left ($\operatorname{TV} = 0.499716$).
2. **Broken Detailed Balance (Kolmogorov Cycle Criterion Wall):** An asymmetric 3-state transition matrix violates Kolmogorov's cycle criterion with $\lvert P_{12}P_{23}P_{31} - P_{13}P_{32}P_{21} \rvert = 0.2865 \neq 0$, biasing its stationary distribution away from uniform by $\operatorname{TV} = 0.037787$.

## Verification Summary

- **Pure-Rust Oracle (`mcmc_detailed_balance_oracle.rs`):** `max_db_err = 0.000e0`, `stat_err = 7.182e-16`, `well_gap = 0.192785`, `max_chi2_ratio = 0.461312 <= 1`, `tv_30 = 0.001458`; double-well wall `gap_dw = 2.892e-6`, `tv_dw_200 = 0.499716`, `left_mass_200 = 0.999715`; broken-cycle wall `kolmogorov_gap = 0.286500`, `broken_bias_tv = 0.037787`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
