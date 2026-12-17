# Cramér Large Deviations Rate Function, Sanov KL Duality & Cauchy Wall

## Overview

This suite formally verifies Cramér's large deviations rate function $I(a) = \sup_\theta (\theta a - \Lambda(\theta))$, exact Legendre-Fenchel duality for Bernoulli($1/2$) and Gaussian($0,1$) sums, Pinsker's quadratic lower bound, and exact finite-$n$ binomial convergence to $I(0.7)$, contrasted with the **heavy-tailed Cauchy breakdown wall** where absence of a finite cumulant generating function destroys exponential concentration completely.

## Mathematical Formulation

For i.i.d. random variables $X_i$ with cumulant generating function $\Lambda(\theta) = \ln \mathbb{E}[e^{\theta X_1}]$, Cramér's theorem governs rare-event tail decay:

$$
\lim_{n \to \infty} -\frac{1}{n} \ln \mathbb{P}(\bar{X}_n \ge a) = I(a) = \sup_{\theta \in \mathbb{R}} \bigl(\theta a - \Lambda(\theta)\bigr).
$$

1. **Exact Bernoulli($1/2$) Rate & Legendre Duality**: at $a = 0.7$, $I(0.7) = D_{\mathrm{KL}}(\mathrm{Ber}(0.7) \Vert \mathrm{Ber}(0.5)) = 0.082282878505$, verified against optimal tilting $\theta^{\ast} = \ln(7/3)$ to $5.551 \times 10^{-17}$, strictly above Pinsker's bound $2(a - 1/2)^2 = 0.08$ (margin $+0.002283$).
2. **Exact Binomial Tail Convergence**: $-\frac{1}{n}\ln \mathbb{P}(\bar{X}_n \ge 0.7)$ descends monotonically from $0.114275$ ($n=50$) to $0.101455$ ($n=100$) to $0.088744$ ($n=400$), staying strictly above $I(0.7)$ (Chernoff upper bound holds at every $n$), with tail probability $3.833 \times 10^{-16}$ at $n = 400$.
3. **Honest Failure Wall (Heavy-Tailed Cauchy Sample Mean)**: for i.i.d. standard Cauchy variables, $\bar{X}_n \stackrel{d}{=} X_1$ for every $n$, so $\mathbb{P}(\bar{X}_n \ge 1) = \frac{1}{4} = 0.25$ identically at every $n$ — over $6.52 \times 10^{14}\times$ heavier than Bernoulli at $n = 400$ with $I_{\text{Cauchy}} \equiv 0$.

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Bernoulli rate $I(0.7)$ Legendre duality error | $5.551 \times 10^{-17}$ | $< 10^{-15}$ | PASS |
| Pinsker lower bound margin $I(0.7) - 0.08$ | $0.002282878505$ | $> 0.0022$ | PASS |
| Empirical rate gap at $n = 50, 100, 400$ | $0.0320 \to 0.0192 \to 0.0065$ | strictly decreasing | PASS |
| Wall: Cauchy tail $\mathbb{P}(\bar{X}_{400} \ge 1)$ | $0.250000000000$ | exact $1/4$ | WALL VERIFIED |
| Wall: Cauchy / Bernoulli tail ratio ($n=400$) | $6.522 \times 10^{14}$ | $> 10^{14}\times$ heavier | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`CramerChernoffLargeDeviationsMathlib.lean`)**: 16 theorems (Gaussian rate nonnegativity, Legendre-Fenchel complete square, Pinsker exact value & margin, monotone finite-$n$ convergence, derivative identity, and Cauchy breakdown disproofs).
- **Standalone Zero-Mathlib (`CramerChernoffLargeDeviationsStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Cramér Legendre-Fenchel, `8x8` Sanov KL convex rate, `6x6` Pinsker quadratic lower bound).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
