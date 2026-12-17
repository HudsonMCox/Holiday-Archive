# Continued Fractions, Pell's Equation $x^2 - D y^2 = 1$ & Hurwitz Diophantine Bound

## 1. Domain & Governing Mathematics

For every non-square positive integer $D$, the continued fraction expansion of $\sqrt{D} = [a_0; \overline{a_1, \dots, a_L}]$ is purely periodic after $a_0$, and its convergents $p_k / q_k$ satisfy the unimodular determinant recurrence

$$
p_k q_{k-1} - p_{k-1} q_k = (-1)^{k-1}.
$$

At the end of the first (even $L$) or second (odd $L$) period, $(x_1, y_1) = (p_{L-1}, q_{L-1})$ or $(p_{2L-1}, q_{2L-1})$ yields the exact fundamental unit of Pell's equation

$$
x^2 - D y^2 = 1,
$$

with all further solutions generated multiplicatively by the Brahmagupta-Fibonacci composition identity:

$$
(x_1 x_2 + D y_1 y_2)^2 - D (x_1 y_2 + y_1 x_2)^2 = (x_1^2 - D y_1^2)(x_2^2 - D y_2^2).
$$

By Hurwitz's theorem, every irrational $\alpha$ admits infinitely many rational approximations satisfying $\lvert \alpha - p/q \rvert < 1 / (\sqrt{5}\,q^2)$, and the constant $1 / \sqrt{5} \approx 0.4472136$ is sharp for the golden ratio $\phi = [1; \overline{1}]$.

## 2. Pure-Rust Numerical Oracle & Honest Obstruction Walls

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Bhaskara/Fermat Challenge ($D = 61$, period $11$) | Exact fundamental $(x, y)$ in `i128` | $x = 1{,}766{,}319{,}049$, $y = 226{,}153{,}980$, $x^2 - 61 y^2 = 1$ exact |
| Fundamental Solutions ($D = 13, 29$) | Exact fundamental $(x, y)$ | $D = 13$: $(649, 180)$; $D = 29$: $(9801, 1820)$, residual $= 1$ |
| Hurwitz Sharp Constant ($\phi$ convergents) | $q^2 \lvert \phi - p/q \rvert$ vs. $1/\sqrt{5} = 0.44721360$ | Range $[0.38196601, 0.47213595]$ ($12 / 25 < 1 / \sqrt{5}$) |
| Honest Perfect-Square & Mod-3 Walls | $D = 9$ ($y \ge 1$) and $x^2 - 3 y^2 = -1$ | $0 / 10{,}000$ solutions ($x^2 \equiv 2 \pmod{3}$ impossible) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayPellContinuedFractionMaster.lean`):** Machine-checked proofs of Brahmagupta composition, unit doubling, exact `D = 2, 3, 13, 29, 61` fundamental solutions, mod-3 impossibility of $x^2 - 3 y^2 = -1$, perfect-square non-existence, and convergent determinant invariance (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayPellContinuedFractionVerified.lean`):** Pure kernel-checked integer Pell & Hurwitz theorems combined with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
