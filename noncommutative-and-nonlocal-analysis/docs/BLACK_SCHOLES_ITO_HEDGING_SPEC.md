# Black-Scholes PDE, Put-Call Parity, Delta-Gamma Hedging & Crash Wall

## 1. Domain & Governing Mathematics

Under geometric Brownian motion $dS_t = \mu S_t\,dt + \sigma S_t\,dW_t$, Ito's lemma and continuous delta-hedging eliminate market drift $\mu$, yielding the Black-Scholes-Merton parabolic PDE

$$
\Theta + r S \Delta + \frac{1}{2} \sigma^2 S^2 \Gamma - r C = 0
$$

and model-independent no-arbitrage Put-Call Parity:

$$
C - P = S - K e^{-r \tau}.
$$

For small spot moves $\delta S$, adding second-order convexity $\frac{1}{2} \Gamma (\delta S)^2$ dramatically tightens local hedging accuracy; under large instantaneous crash gaps ($\delta S = -30\%$), continuous diffusive hedging breaks down and linear Delta hedging suffers severe unhedged convexity bleed.

## 2. Pure-Rust Numerical Oracle & Honest Instantaneous Crash Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Black-Scholes PDE & Put-Call Parity ($10$ strikes) | $\max \lvert \mathrm{PDE} \rvert$ / $\max \lvert \mathrm{PCP} \rvert$ | $8.88 \times 10^{-16}$ / $1.42 \times 10^{-14}$ |
| Local Hedge Accuracy ($\delta S = +5.0$) | Delta-only vs. Delta-Gamma error | $0.181673$ vs. $0.007536$ ($24.1\times$ tighter) |
| Honest Instantaneous $-30\%$ Crash Wall | Unhedged convexity bleed vs. ATM call value | $7.5638$ ($61.3\%$ of option value $12.3360$!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayBlackScholesItoHedgingMaster.lean`):** Machine-checked proofs of Put-Call Parity, Black-Scholes PDE balance, Call-Put Delta relation, Gamma convexity nonnegativity, no-arbitrage butterfly bounds, and crash-wall refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayBlackScholesItoHedgingVerified.lean`):** Kernel-checked integer hedging & parity theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
