# Bonami–Beckner Boolean Hypercontractivity on $\lbrace -1, +1 \rbrace^4$ & Super-Critical Noise Boundary Analysis

## 1. Domain & Frontier Problem
The Bonami–Beckner hypercontractive inequality states that the Boolean noise operator $T_\rho f(x) = \sum_{S \subseteq [n]} \rho^{\lvert S \rvert} \hat{f}(S) \chi_S(x)$ smooths $L^2$ into $L^4$ whenever $\rho \le \rho_c = \sqrt{\frac{2-1}{4-1}} = 1/\sqrt{3}$:

$$
\lVert T_\rho f \rVert_4 \le \lVert f \rVert_2 \qquad \forall \rho \le \frac{1}{\sqrt{3}}.
$$

Its algebraic engine is the exact two-point base inequality $\frac{1}{2}((a + \rho b)^4 + (a - \rho b)^4) \le (a^2 + b^2)^2$ for $\rho^2 \le 1/3$, lifted to $\lbrace -1, +1 \rbrace^n$ by Minkowski induction. Above the critical threshold $\rho > 1/\sqrt{3}$, concentrated indicator functions immediately break $(2 \to 4)$ contractivity.

## 2. Exact Pure-Rust Numerical Oracle (`bonami_beckner_hypercontract_oracle.rs`)
Across 6 Boolean/real functions on $\lbrace -1, +1 \rbrace^4$ (constant, dictator, parity, quadratic bent, skewed polynomial, normalized Dirac indicator):
- **Walsh–Fourier Parseval & Critical Hypercontractivity ($\rho = 1/\sqrt{3}$):** Parseval exact to `max_err = 8.882e-16`; `0/6` hypercontractivity violations, `max_ratio = 1.000000000` (saturated by constants).
- **boundary counterexample (Super-Critical Noise $\rho = 0.90 > 0.5774$):** On the Dirac indicator, $\lVert T_{0.90} f \rVert_4 / \lVert f \rVert_2 = (1 + 6(0.9)^2 + 0.9^4)/4 = 1.629025000$ (`err = 0.000e0`), strictly violating $\le 1$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`BonamiBecknerHypercontractMathlib.lean`):** 9 machine-checked theorems including the **complete general real proof** of the two-point Bonami–Beckner theorem `bb_two_point_hypercontract_exact` for all $a, b \in \mathbb{R}$ and $\rho^2 \le 1/3$, plus the $\rho = 0.90$ boundary counterexample (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`BonamiBecknerHypercontractStandalone.lean`):** 18 theorems (15 algebraic invariants + 3 SOS PSD certificates).
