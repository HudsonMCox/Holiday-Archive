# Symbolic Dynamics, Perron–Frobenius Topological Entropy & (d, k)-RLL Constrained Coding

- **Mathlib4 Suite:** `HolidaySymbolicRllEntropyMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidaySymbolicRllEntropyVerified.lean`
- **Pure-Rust Numerical Oracle:** `symbolic_rll_entropy_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `9` proved + `1` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

A shift of finite type (SFT) with binary adjacency matrix $A$ has topological entropy equal to the logarithm of its Perron–Frobenius spectral radius $\lambda_{\mathrm{PF}}(A)$:

$$
h_{\mathrm{top}}(\Sigma_A) = \lim_{n \to \infty} \frac{1}{n} \log_2 |W_n| = \log_2 \lambda_{\mathrm{PF}}(A).
$$

The unique **Shannon–Parry maximal-entropy Markov measure** $P_{ij} = A_{ij} r_j / (\lambda r_i)$ achieves $H(P) = h_{\mathrm{top}}(\Sigma_A)$ identically, strictly outperforming naive uniform branching. For industrial $(d, k)$-Run-Length-Limited (RLL) storage channels, the Adler–Coppersmith–Hassner (ACH) state-splitting theorem guarantees a finite-state sliding-block encoder at rational rate $p/q$ if and only if $p/q \le C(d, k) = \log_2 \lambda_{\mathrm{PF}}(A_{d,k})$.

## 2. Verified Formal & Numerical Results

- **Golden-Mean SFT (Forbidden `11`):** Perron root $\lambda = \phi = 1.618033988750$ (`err = 2.220e-16`), Shannon–Parry entropy matches $h_{\mathrm{top}} = 0.694241913631$ bits/symbol to `1.110e-16`, strictly beating naive uniform branching (`0.666667` bits).
- **Industrial RLL Capacities:** $C(1, 3) = 0.551463$ bits/ch and $C(2, 7) = 0.517370$ bits/ch (both ACH-feasible at rate $1/2$).
- **Honest Capacity Wall:** Formally proves $\lambda_{(1,3)}^3 < 4$, certifying that rate $2/3 = 0.6667 > C(1, 3)$ is information-theoretically impossible.
