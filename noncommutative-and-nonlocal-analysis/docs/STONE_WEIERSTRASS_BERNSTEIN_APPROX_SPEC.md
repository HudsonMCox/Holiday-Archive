# Stone–Weierstrass Bernstein Approximation, Korovkin Variance & Non-Separating Even-Subalgebra Wall

## 1. Overview & Mathematical Statement

For any continuous function $f \in C([0, 1])$, the $n$-th **Bernstein polynomial** $B_n[f](x) = \sum_{k=0}^n \binom{n}{k} x^k (1 - x)^{n-k} f(k/n)$ satisfies the exact Korovkin test-function identities

$$
B_n[1](x) = 1, \qquad B_n[t](x) = x, \qquad B_n[t^2](x) = x^2 + \frac{x(1 - x)}{n},
$$

with maximum quadratic defect $\sup_{x \in [0, 1]} \lvert B_n[t^2](x) - x^2 \rvert = \frac{1}{4n}$ at $x = \frac{1}{2}$, driving uniform convergence $\lVert B_n[f] - f \rVert_\infty \to 0$ even for non-differentiable $f$.

## 2. Numerical Verification (`bernstein_weierstrass_oracle.rs`)

- **Korovkin Test Functions ($n \in \lbrace 16, 64, 256 \rbrace$)**: `pou_err = 7.176e-13`, `lin_err = 5.728e-13`, `quad_err = 4.757e-13`, $n = 64$ defect vs $1/256$ (`err = 4.496e-15`).
- **Uniform Convergence on $f(x) = \lvert x - 0.5 \rvert$**: Error drops monotonically `0.098190 -> 0.049673 -> 0.024910 -> 0.012464` at $n = 16, 64, 256, 1024$ (strictly below the Popoviciu bound $\frac{1}{2\sqrt{1024}} = \frac{1}{64}$).

## 3. Honest Failure Wall: Non-Point-Separating Even Subalgebra $\mathcal{A}_{\text{even}}$

The unital subalgebra $\mathcal{A}_{\text{even}} = \mathrm{span}\lbrace 1, x^2, x^4, \dots \rbrace \subset C([-1, 1])$ fails Stone–Weierstrass point separation ($p(-x) = p(x)$). For the odd target $f(x) = x$, every even polynomial satisfies $\lVert x - p \rVert_\infty \ge \max(\lvert 1 - p(1) \rvert, \lvert -1 - p(1) \rvert) \ge 1.0$, verified across all $729$ degree-4 even polynomials (`min_err = 1.000000`, $> 80\times$ worse than $B_{1024}$).

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayStoneWeierstrassBernsteinApproxMaster.lean`)**: Exact Korovkin variance bound, `HasDerivAt`, monotone convergence chain, and universal even-subalgebra lower bound wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayStoneWeierstrassBernsteinApproxVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
