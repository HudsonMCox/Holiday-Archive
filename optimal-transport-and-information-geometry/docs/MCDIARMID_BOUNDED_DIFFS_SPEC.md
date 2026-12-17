# McDiarmid Bounded-Differences Concentration, Efron–Stein & Parity Sensitivity Wall

## 1. Domain & Frontier Problem
For a function $f : \mathcal{X}_1 \times \dots \times \mathcal{X}_n \to \mathbb{R}$ satisfying bounded coordinate differences $\lvert f(x) - f(x^{(i)}) \rvert \le c_i$, the Efron–Stein variance inequality and McDiarmid's martingale concentration bound give

$$
\operatorname{Var}(f) \le \frac{1}{4}\sum_{i=1}^n c_i^2, \qquad \mathbb{P}\!\left(f(X) - \mathbb{E}[f(X)] \ge t\right) \le \exp\!\left(-\frac{2 t^2}{\sum_{i=1}^n c_i^2}\right).
$$

Smooth empirical means ($c_i = 1/n$) concentrate exponentially with $\sum c_i^2 = 1/n$, whereas discontinuous high-sensitivity functions such as XOR parity ($c_i = 1$) blow up $\sum c_i^2$ by $n^2$, rendering McDiarmid vacuous.

## 2. Exact Pure-Rust Numerical Oracle (`mcdiarmid_bounded_diff_oracle.rs`)
Over all $2^{12} = 4096$ states on $\lbrace 0, 1 \rbrace^{12}$:
- **Exact Efron–Stein Saturation & McDiarmid Tails:** Empirical mean $f(x) = \frac{1}{12}\sum x_i$ attains $\operatorname{Var}(f) = 1/48$ matching $\frac{1}{4}\sum c_i^2 = 1/48$ to `err = 1.037e-15`, with `0/6` McDiarmid tail violations (`3.60x` margin at $t = 1/3$).
- **Honest Failure Wall (XOR Parity Sensitivity):** Flipping any single bit flips parity by $c_i = 1$, inflating $\sum c_i^2 = 12$ by `144x`, keeping $\operatorname{Var}(g) = 1/4$ (`12x` larger), and leaving McDiarmid's bound vacuous at `0.959189`.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayMcdiarmidBoundedDiffsMaster.lean`):** 16 machine-checked theorems including the general $O(1/n)$ Efron–Stein mean variance and $n^2$ parity sensitivity blowup (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayMcdiarmidBoundedDiffsVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
