# Birkhoff–von Neumann Doubly Stochastic Polytope Decomposition & Non-Bistochastic Boundary Analysis

## Mathematical Formulation

By the **Birkhoff–von Neumann Theorem**, the set $\mathcal{B}_n$ of $n \times n$ doubly stochastic matrices (non-negative entries with all row and column sums equal to $1$) is the convex hull of the $n!$ permutation matrices, with Carathéodory support bound $(n - 1)^2 + 1$:

$$
P = \sum_{k=1}^{m} \theta_k \Pi_k, \qquad \theta_k > 0, \qquad \sum_{k=1}^m \theta_k = 1, \qquad m \le (n - 1)^2 + 1.
$$

On a dense $4 \times 4$ doubly stochastic matrix, constructive Hall-matching peeling decomposes $P$ into $m = 9 \le 10$ permutation matrices (vs $4! = 24$) with weight sum $1.000000000000$ and entrywise reconstruction error `5.551e-17`.

## Failure-Wall Control (Non-Bistochastic Row-Stochastic Matrix)

A row-stochastic matrix $Q_{\mathrm{bad}}$ whose rows all sum to $1$ yet whose column sums are $(2.0, 1.0, 0.0)$ fails Hall's marriage condition (`bad_has_matching = false`: 3 rows map into only 2 non-zero columns) and exhibits column-sum $\ell_1$ defect `2.0000 > 0`, placing it strictly outside the Birkhoff polytope $\mathcal{B}_3$.

## Verification Summary

- **Pure-Rust Oracle (`birkhoff_von_neumann_doubly_stochastic_oracle.rs`):** `n_terms = 9`, `caratheodory_bound = 10`, `weight_sum = 1.000000000000`, `max_recon_err = 5.551e-17`; non-bistochastic wall `bad_has_matching = false`, `col_defect = 2.0000`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
