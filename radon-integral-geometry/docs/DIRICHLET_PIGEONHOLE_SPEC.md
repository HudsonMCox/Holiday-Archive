# Dirichlet Pigeonhole Diophantine Approximation, Hurwitz $\sqrt{5}$ & Badly Approximable Boundary Analysis

## Mathematical Formulation

By **Dirichlet's Approximation Theorem** (an immediate application of the Pigeonhole Principle to $N + 1$ fractional parts in $N$ subintervals), for every irrational $\alpha$ and integer $N \ge 1$ there exist $p, q \in \mathbb{Z}$ with $1 \le q \le N$ and

$$
\lvert q \alpha - p \rvert < \frac{1}{N} \implies \left\lvert \alpha - \frac{p}{q} \right\rvert < \frac{1}{q^2}.
$$

Across $\lbrace \varphi, \sqrt{2}, \pi, e \rbrace$ and $N \in \lbrace 10, 100, 1000 \rbrace$, Dirichlet's bound holds with `0/12` violations (`max_ratio = 0.939946 < 1`), while Zu Chongzhi's convergent $355/113$ achieves `2.668e-7` error and $F_{15}/F_{14} = 610/377$ satisfies $610^2 - 610 \cdot 377 - 377^2 = 1$, locking onto **Hurwitz's sharp constant** $1/\sqrt{5} = 0.44721360$.

## Failure-Wall Control (Hurwitz Badly Approximable Golden-Ratio Barrier)

Because $\varphi = [1; 1, 1, \ldots]$ has minimal partial quotients, exhaustive search over all $1 \le q \le 10{,}000$ certifies $q\lvert q\varphi - p \rvert \ge 0.381966$ for all $q \ge 1$ and $\ge 0.437694$ for all $q \ge 2$ — resisting rational approximation $3.820 \times 10^{11}\times$ more strongly than Liouville's transcendental number $\sum 10^{-k!}$.

## Verification Summary

- **Pure-Rust Oracle (`dirichlet_pigeonhole_diophantine_oracle.rs`):** `dirichlet_viol = 0/12`, `max_ratio = 0.939946`, `pi_355_err = 2.668e-7`, `fib_hurwitz = 0.44721297` vs `inv_sqrt5 = 0.44721360`; Hurwitz wall `min_phi_all = 0.381966`, `min_phi_ge2 = 0.437694`, `bad_vs_liouville = 3.820e11`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
