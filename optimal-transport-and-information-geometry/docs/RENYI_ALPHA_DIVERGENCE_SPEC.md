# Rényi $\alpha$-Divergence Monotonicity, Bhattacharyya / $\chi^2$ / KL Links & Tail-Blowup Boundary Analysis

## 1. Domain & Frontier Problem
The Rényi $\alpha$-divergence interpolates smoothly across the entire spectrum of information-theoretic divergences for $\alpha \in (0, 1) \cup (1, \infty)$:

$$
D_\alpha(P \Vert Q) = \frac{1}{\alpha - 1} \ln \sum_{i} p_i^\alpha q_i^{1-\alpha}.
$$

It is monotonically non-decreasing in $\alpha$, equals $-2\ln \mathrm{BC}(P, Q)$ at $\alpha = 1/2$, converges to $D_{\mathrm{KL}}(P \Vert Q)$ as $\alpha \to 1$, equals $\ln(1 + \chi^2(P \Vert Q))$ at $\alpha = 2$, and limits to $D_\infty(P \Vert Q) = \max_i \ln(p_i / q_i)$. Two sharp boundary counterexamples bound practical use: strict asymmetry ($D_2(P \Vert Q) \ne D_2(Q \Vert P)$) and extreme sensitivity of $D_\infty$ to microscopic tail ratios.

## 2. Exact Pure-Rust Numerical Oracle (`renyi_alpha_divergence_oracle.rs`)
On $P = (0.50, 0.25, 0.20, 0.05)$ vs. $Q = (0.25, 0.25, 0.25, 0.25)$:
- **Strict Monotone Ladder:** $D_{0.25} = 0.067097 < D_{0.5} = 0.125957 < D_{\mathrm{KL}} = 0.221473 < D_2 = 0.350657 < D_4 = 0.490273 < D_\infty = 0.693147 = \ln 2$.
- **Exact Special-Case Identities:** Bhattacharyya error `0.000e0`, $\chi^2$ error `1.665e-16` ($1 + \chi^2 = 1.42$ exact), KL limit error `1.518e-8` at $\alpha = 1 + 10^{-7}$, $D_\infty$ error `0.000e0`.
- **boundary counterexample A (Asymmetry):** $D_2(Q \Vert P) = \ln(31/16) = 0.661398$ vs. $D_2(P \Vert Q) = \ln(1.42) = 0.350657$ (gap $0.310742$).
- **boundary counterexample B ($\alpha = \infty$ Tail Blowup):** Against $Q_{\mathrm{tail}} = (0.50, 0.25, 0.2499, 0.0001)$, $D_{0.5} = 0.048999$ stays tiny while $D_\infty = \ln(500) = 6.214608$ (`126.83x` amplification).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`RenyisAlphaDivergenceMathlib.lean`):** 9 machine-checked theorems covering monotonicity, exact $\chi^2$ collision identity, reverse-direction asymmetry, and tail-blowup wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`RenyisAlphaDivergenceStandalone.lean`):** 18+ theorems (15 algebraic invariants + 3 SOS PSD certificates).
