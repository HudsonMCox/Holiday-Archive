# Stirling's Asymptotic Formula, Exact Robbins Bounds & Naive Prefactor Wall

## 1. Domain & Governing Mathematics

Robbins's exact non-asymptotic refinement of Stirling's formula brackets $n!$ tightly for EVERY integer $n \ge 1$:

$$
\sqrt{2\pi n}\left(\frac{n}{e}\right)^n \exp\!\left(\frac{1}{12 n + 1}\right) < n! < \sqrt{2\pi n}\left(\frac{n}{e}\right)^n \exp\!\left(\frac{1}{12 n}\right),
$$

with an exponentially shrinking relative bracket width of $1 / (12 n (12 n + 1))$. Adding the second Bernoulli correction $\exp(1/(12 n) - 1/(360 n^3))$ cuts error at $20!$ by over $16{,}000{,}000\times$. Conversely, dropping the $\sqrt{2\pi n}$ Gaussian prefactor in the naive $(n/e)^n$ approximation loses an unbounded $\Theta(\sqrt{n})$ factor ($25.09\times$ at $n = 100$).

## 2. Pure-Rust Numerical Oracle & Honest Naive $(n/e)^n$ Prefactor Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Exact Robbins Bounds ($n = 1 \dots 100$) | Violations & $n = 100$ bracket width | $0 / 100$ violations; width $= 6.939 \times 10^{-7}$ (Stirling err $8.337 \times 10^{-4}$) |
| Asymptotic Series at $20!$ | Plain $\to$ 1-term $\to$ 2-term relative error | $4.158 \times 10^{-3} \to 3.470 \times 10^{-7} \to 2.476 \times 10^{-10}$ ($1.68 \times 10^7\times$ sharper!) |
| Honest Naive $(n/e)^n$ Wall ($n = 100$) | Underprediction factor vs. exact $100!$ | $25.0872\times$ underprediction (vs. $\sqrt{200\pi} = 25.0663$!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayStirlingRobbinsFactorialMaster.lean`):** Machine-checked proofs of strict Robbins lower/upper ordering, exact gap identity $1/(12n) - 1/(12n+1) = 1/(12n(12n+1))$, factorial log-convexity, and naive-prefactor refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayStirlingRobbinsFactorialVerified.lean`):** Kernel-checked integer Stirling & Robbins theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
