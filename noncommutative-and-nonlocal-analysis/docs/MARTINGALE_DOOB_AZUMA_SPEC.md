# Martingale Theory: Doob Optional Stopping, Azuma–Hoeffding & Unbounded Stopping Walls

- **Mathlib4 Suite:** `HolidayMartingaleDoobAzumaMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayMartingaleDoobAzumaVerified.lean`
- **Pure-Rust Numerical Oracle:** `martingale_doob_azuma_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `10` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

For a bounded-difference martingale $M_t$ with $\lvert M_t - M_{t-1} \rvert \le 1$, Doob's Optional Stopping Theorem certifies $\mathbb{E}[M_{\tau}] = M_0$ for bounded/uniformly integrable stopping times, yielding exact Gambler's Ruin absorption probability $P(X_{\tau} = N) = k / N$ and expected duration $\mathbb{E}[\tau] = k(N - k)$. Tail deviations decay exponentially by **Azuma–Hoeffding**:

$$
\mathbb{P}(M_n - M_0 \ge t) \le \exp\!\left(-\frac{t^2}{2n}\right).
$$

## 2. Verified Formal & Numerical Results

- **Doob Optional Stopping ($N = 20$, $k = 7$):** $P(\text{hit } 20) = 0.350000000000$ (`err = 1.55e-15`) and $\mathbb{E}[\tau] = 91.0000000000$ (`err = 4.41e-13`).
- **Azuma–Hoeffding vs Chebyshev ($n = 100$, $t = 40$):** Exact tail `3.925e-5` bounded by Azuma `3.355e-4` vs Chebyshev `0.0625` (`186.3x` tighter).
- **Honest Unbounded-Stopping Wall:** Hitting $+1$ from $0$ has $P(\tau < \infty) = 1$ with $\mathbb{E}[X_\tau] = +1 \neq 0$, whereas truncated $\mathbb{E}[X_{\tau \wedge 400}] = +1.11\mathrm{e}{-15}$.
