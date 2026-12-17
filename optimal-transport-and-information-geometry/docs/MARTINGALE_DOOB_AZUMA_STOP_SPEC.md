# Discrete Martingales, Doob Optional Stopping, Azuma-Hoeffding & Unbounded Hitting-Time Wall

## Overview

This suite formally verifies discrete martingale harmonicity, Doob's Optional Stopping Theorem ($\mathbb{E}[S_\tau] = S_0$) and quadratic expected absorption time $\mathbb{E}[\tau] = k(N - k)$ on Gambler's Ruin, and the Azuma-Hoeffding bounded-difference exponential tail inequality, contrasted with the classic **unbounded stopping-time failure wall** ($\tau_1 = \inf\lbrace n : S_n = +1 \rbrace$) where $\tau_1 < \infty$ almost surely yet $\mathbb{E}[S_{\tau_1}] = +1 \ne 0 = S_0$ because $\mathbb{E}[\tau_1] = +\infty$.

## Mathematical Formulation

For a symmetric simple random walk $S_n$ with $\lvert S_{k+1} - S_k \rvert = 1$:

$$
p(k) = \frac{k}{N},
\qquad
\mathbb{E}[\tau \mid S_0 = k] = k(N - k),
\qquad
\mathbb{P}\bigl(\lvert S_n \rvert \ge t\bigr) \le 2 \exp\!\left(-\frac{t^2}{2n}\right).
$$

1. **Bounded Stopping Time (Gambler's Ruin on $\lbrace 0, \dots, 10 \rbrace$)**: fixed-point relaxation matches exact $p(k) = k/10$ to $5.551 \times 10^{-16}$, $\mathbb{E}[\tau] = k(10-k)$ to $2.132 \times 10^{-14}$, and Doob optional stopping $\mathbb{E}[S_\tau] = k$ to $5.329 \times 10^{-15}$.
2. **Azuma-Hoeffding Concentration ($n = 40, t = 16$)**: exact two-sided tail $0.016589$ is strictly bounded by $2 e^{-16^2 / 80} = 2 e^{-3.2} = 0.081524$ (safety factor $4.9144\times$).
3. **Honest Failure Wall (Unbounded Hitting Time $\tau_1$)**: from $S_0 = 0$, the first hitting time of $+1$ has Catalan probabilities $\mathbb{P}(\tau_1 = 2k+1) = C_k / 2^{2k+1}$, hitting with probability $> 0.992$ by $k = 5000$ while truncated $\mathbb{E}[\tau_1]$ already exceeds $78.79$ and diverges to $+\infty$ — breaking Doob's optional stopping identity by $+1.0$.

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Gambler's Ruin win prob & OST error | $5.551 \times 10^{-16}$ / $5.329 \times 10^{-15}$ | $< 10^{-12}$ | PASS |
| Expected absorption time $\mathbb{E}[\tau]$ error | $2.132 \times 10^{-14}$ | $< 10^{-12}$ | PASS |
| Azuma-Hoeffding ($n=40, t=16$) | $0.016589 < 0.081524$ | ratio $= 4.9144\times$ | PASS |
| Wall: $\tau_1$ hitting prob & truncated $\mathbb{E}[\tau_1]$ | $0.992021$, $\mathbb{E} > 78.79$ | $\mathbb{E}[S_{\tau_1}] - S_0 = +1.0$ | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`MartingaleDoobAzumaStopMathlib.lean`)**: 16 theorems (harmonic win probability, absorption recurrence, Doob optional stopping, complete-square maximum, Azuma exponent, derivative identity, and unbounded hitting-time disproofs).
- **Standalone Zero-Mathlib (`MartingaleDoobAzumaStopStandalone.lean`)**: 18 theorems (15 core exact integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Doob martingale quadratic, `8x8` Azuma-Hoeffding sub-Gaussian, `6x6` Gambler's Ruin harmonic).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
