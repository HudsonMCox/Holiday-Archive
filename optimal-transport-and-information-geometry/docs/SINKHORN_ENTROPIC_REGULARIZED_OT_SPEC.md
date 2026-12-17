# Sinkhorn-Knopp Entropic Optimal Transport, Marginal Scaling & Blur / Underflow Walls

## 1. Domain & Frontier Problem
Entropic optimal transport regularizes the Kantorovich linear program with negative Shannon entropy:

$$
\mathrm{OT}_\varepsilon(a, b) = \min_{P \in U(a, b)} \langle C, P \rangle + \varepsilon \sum_{i,j} P_{ij}(\log P_{ij} - 1),
$$

whose unique minimizer has the Gibbs scaling form $P^\varepsilon = \operatorname{diag}(u) K \operatorname{diag}(v)$ with $K_{ij} = \exp(-C_{ij}/\varepsilon)$, computed via alternating Sinkhorn-Knopp projections. Two operational walls bound naive deployments: (a) large $\varepsilon$ induces severe entropic blur collapsing $P^\varepsilon \to a \otimes b$, and (b) tiny $\varepsilon$ without log-domain stabilization triggers catastrophic IEEE-754 exponential underflow.

## 2. Exact Pure-Rust Numerical Oracle (`sinkhorn_knopp_ot_oracle.rs`)
On $C_{ij} = \lvert i - j \rvert$ over $\lbrace 0, 1, 2, 3 \rbrace$ with $a = (0.4, 0.3, 0.2, 0.1)$ and $b = (0.1, 0.2, 0.3, 0.4)$:
- **Exact Unregularized $W_1$ & Independent Product Cost:** Exact $W_1(a, b) = 0.3 + 0.4 + 0.3 = 1.000000$, independent product cost $\langle C, a \otimes b \rangle = 1.420000$.
- **Sharp Low-Entropy Sinkhorn:** At $\varepsilon = 0.25$, cost $= 1.000201264$ (`marg_err = 5.551e-17`); at $\varepsilon = 0.05$, cost $= 1.000000000$ (`gap_to_OT0 = 2.220e-16`, `marg_err = 5.551e-17`).
- **Honest Failure Wall A (Large-$\varepsilon$ Entropic Blur):** At $\varepsilon = 20.0$, cost inflates to $1.395213007$ ($+39.52\%$ excess over exact $1.0$, approaching $1.42$).
- **Honest Failure Wall B (Un-Stabilized Exp-Domain Underflow):** At $\varepsilon = 10^{-4}$, off-diagonals underflow to `0.0` freezing marginal error at `0.300000` on $C$, while the equivalent shifted cost $C + 1$ immediately underflows every entry to `exp(-10000) === 0.0` producing `NaN`.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidaySinkhornEntropicRegularizedOtMaster.lean`):** 16 machine-checked theorems covering exact $W_1$, independent cost $1.42$, Gibbs gauge invariance, cost-shift plan invariance, coupling nonnegativity, and both failure walls (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidaySinkhornEntropicRegularizedOtVerified.lean`):** 18 theorems (15 exact integer invariants + 3 Holiday Mode-1 SOS PSD certificates).
