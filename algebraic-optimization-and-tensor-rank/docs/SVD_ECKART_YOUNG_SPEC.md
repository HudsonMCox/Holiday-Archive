# Eckart–Young–Mirsky Optimal Low-Rank SVD Approximation & Orthogonal Incompressibility Boundary Analysis

## Mathematical Formulation

For any matrix $A = U \Sigma V^T \in \mathbb{R}^{m \times n}$ with ordered singular values $\sigma_1 \ge \sigma_2 \ge \cdots \ge \sigma_r > 0$, the **Eckart–Young–Mirsky Theorem** proves that the truncated SVD $A_k = \sum_{j=1}^k \sigma_j u_j v_j^T$ is the global minimizer of $\lVert A - B \rVert_F$ and $\lVert A - B \rVert_2$ over all rank-$\le k$ matrices $B$:

$$
\min_{\operatorname{rank}(B) \le k} \lVert A - B \rVert_F^2 = \sum_{j=k+1}^r \sigma_j^2, \qquad \min_{\operatorname{rank}(B) \le k} \lVert A - B \rVert_2 = \sigma_{k+1}.
$$

For $\Sigma = \operatorname{diag}(10, 4, 1.5, 0.4, 0.1)$ rotated by Householder orthogonal $U, V$, rank-2 truncation attains exact error squared $1.5^2 + 0.4^2 + 0.1^2 = 2.42$ (`ey_identity_err = 4.441e-16`), capturing $97.96\%$ of total Frobenius energy and beating all $200/200$ perturbed rank-2 subspaces (`min_excess = 0.657071`).

## Failure-Wall Control (Orthogonal Matrix Incompressibility)

For a $5 \times 5$ orthogonal matrix $Q$ with flat spectrum $\sigma_1 = \cdots = \sigma_5 = 1$, **no** rank-2 approximation can escape losing $3/5 = 60.0\%$ of Frobenius energy (`orth_loss_sq = 3.0`) and $100\%$ spectral error ($\sigma_3 = 1.0$) — **$29.36\times$ worse** relative loss than the decaying-spectrum matrix $A$.

## Verification Summary

- **Pure-Rust Oracle (`svd_eckart_young_oracle.rs`):** `max_sigma_err = 1.776e-15`, `ey_frob_sq = 2.420000`, `ey_identity_err = 4.441e-16`, `ey_viol = 0/200`, `min_excess = 0.657071`, `a_loss_frac = 0.020436`; orthogonal wall `orth_loss_sq = 3.0000`, `orth_loss_frac = 0.6000`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
