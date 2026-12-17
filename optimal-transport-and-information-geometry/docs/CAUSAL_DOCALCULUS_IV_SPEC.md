# Causal Do-Calculus, Pearl Backdoor Adjustment & Balke–Pearl IV Polytopes

- **Mathlib4 Suite:** `HolidayCausalDoCalculusIvMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayCausalDoCalculusIvVerified.lean`
- **Pure-Rust Numerical Oracle:** `causal_docalculus_iv_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `1` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

Observational conditional expectations $P(Y \mid X)$ can exhibit **Simpson's Paradox sign reversal** relative to interventional distributions $P(Y \mid \operatorname{do}(X))$. When an admissible confounder set $Z$ satisfies Pearl's backdoor criterion,

$$
P(Y = 1 \mid \operatorname{do}(X = x)) = \sum_z P(Y = 1 \mid X = x, Z = z) P(Z = z).
$$

Under **unmeasured confounding** $U$ with a binary instrumental variable $Z \to X \to Y$, the **Balke–Pearl linear-programming polytope** produces tight, sharp nonparametric bounds $[L_{\mathrm{BP}}, U_{\mathrm{BP}}]$ on the Average Causal Effect $\mathrm{ACE} = P(Y_1 = 1) - P(Y_0 = 1)$ strictly sharpening Manski's width-1 natural bounds.

## 2. Verified Formal & Numerical Results

- **Simpson's Paradox Reversal:** Naive observational difference `-0.300000` (wrong sign) vs Pearl Backdoor ATE `+0.100000000000` (`err = 2.776e-17`).
- **Balke–Pearl Sharp IV Polytope (`true ACE = +0.4500`):** Naive association `+0.1500` (biased by `0.3000`); Manski `[-0.4250, +0.5750]` (`width = 1.0000`) vs Balke–Pearl `[+0.1500, +0.4500]` (`width = 0.3000`, `3.33x` tighter, strictly certifies $\mathrm{ACE} > 0$).
- **Honest Weak-Instrument Wall ($Z \perp X$):** Interval width collapses to `1.0000`, matching Manski's no-IV bound identically.
