# Gibbs-Shannon Relative Entropy (KL), Pinsker Inequality & Data-Processing / Support Wall

## Overview

This specification documents the formally verified Holiday suite for **Gibbs-Shannon Relative Entropy (KL), Pinsker Inequality & Data-Processing / Support Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidayPinskerKlDpiMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidayPinskerKlDpiVerified.lean`).

## Live Holiday Campaign Summary

| Metric | Value |
| :--- | :--- |
| **Mode-1 SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **Mode-2 Zero-LLM Proved** | `12` |
| **Mode-2 Zero-LLM Disproved (Failure Walls)** | `0` |
| **OOD Boundary Generalization AUC** | `1.0000` |
| **OOD Best Classification Accuracy** | `1.0000` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For probability distributions $P, Q$ on a finite alphabet $\mathcal{X}$ with $P \ll Q$, the Kullback-Leibler divergence $D_{\mathrm{KL}}(P \Vert Q) = \sum_x P(x) \ln(P(x)/Q(x))$ satisfies Gibbs' inequality ($D_{\mathrm{KL}} \ge 0$), the Pinsker-Csiszár-Kullback bound, and the Data-Processing Inequality (DPI) under any Markov channel $K$:

$$
D_{\mathrm{KL}}(P \Vert Q) \ge 2 \cdot \mathrm{TV}(P, Q)^2 = \frac{1}{2} \lVert P - Q \rVert_1^2, \qquad D_{\mathrm{KL}}(K P \Vert K Q) \le D_{\mathrm{KL}}(P \Vert Q).
$$

For the Binary Symmetric Channel $\mathrm{BSC}(p)$, Strong DPI sharpens the contraction factor to $\eta_{\mathrm{KL}}(\mathrm{BSC}(p)) = (1 - 2p)^2$.

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Gibbs & Pinsker Sweep (`200` pairs on $\Delta_7$):** `0/200` Gibbs violations, `0/200` Pinsker violations (`min_ratio = 1.156857`), exact diagonal $D_{\mathrm{KL}}(P \Vert P) = 0$.
- **Asymptotic Pinsker Tightness:** Bernoulli$(1/2 + 10^{-3}) \Vert$ Bernoulli$(1/2)$ attains $D_{\mathrm{KL}} / (2 \mathrm{TV}^2) = 1.000000667 = 1 + \frac{2}{3}\varepsilon^2$.
- **Data-Processing Inequality (`100` Markov channels $8 \to 6$):** `0/100` DPI violations (`max_eta_KL = 0.079648`, `mean_eta_KL = 0.025723`). On $\mathrm{BSC}(0.2)$, contraction ratio `0.336474` strictly satisfies Strong DPI $\le (1 - 2(0.2))^2 = 0.36$.
- **Honest Failure-Wall Controls:**
  - *Support violation wall:* $P = [0.25, 0.75]$, $Q = [0, 1]$ yields $D_{\mathrm{KL}}(P \Vert Q) = +\infty$ despite $\mathrm{TV}(P, Q) = 0.25$, refuting any universal reverse Pinsker bound.
  - *Asymmetry wall:* $P = [0.95, 0.05]$, $Q = [0.5, 0.5]$ gives $D_{\mathrm{KL}}(P \Vert Q) = 0.494632$ vs $D_{\mathrm{KL}}(Q \Vert P) = 0.830366$ (`1.6788x` asymmetry).
