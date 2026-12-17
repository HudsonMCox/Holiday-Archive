# Borel–Cantelli Lemmas (BC1/BC2) & Dependent Nested-Interval Boundary Analysis

## 1. Mathematical Overview

The **First Borel–Cantelli Lemma (BC1)** proves that $\sum_{n=1}^\infty \mathbb{P}(A_n) < \infty \implies \mathbb{P}(A_n \text{ i.o.}) = 0$ unconditionally, while the **Second Borel–Cantelli Lemma (BC2)** proves that for **independent** events, $\sum_{n=1}^\infty \mathbb{P}(A_n) = \infty \implies \mathbb{P}(A_n \text{ i.o.}) = 1$ via the survival estimate $\prod_{k=M}^N (1 - p_k) \le \exp(-\sum_{k=M}^N p_k) \to 0$.

## 2. Numerical Oracle Verification (`borel_cantelli_tail_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| BC1 convergent Basel series $p_n = 1/n^2$ | $\sum n^{-2} = \pi^2/6$, tail $\le 1/(N-1)$ | `basel_err = 1.510e-14`, `tail_1000 = 0.001001`, `bc1_viols = 0` | PASS |
| BC2 independent harmonic $p_k = 1/k$ | Exact telescoping survival $\prod_{k=2}^N (1-1/k) = 1/N$ | `max_prod_err = 1.388e-17`, `win_err = 8.890e-18`, `exp_viols = 0` | PASS |
| Dependent Nested-Interval Wall $A_n = [0, 1/n)$ | $\sum_{k=2}^{10000} P(A_k) = 8.7876 \to \infty$ yet $P(\limsup A_n) = 0$ | `wall_dep_m1000 = 0.0010`, `wall_gap = 0.9990` | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Dropping independence in BC2 invalidates the conclusion: for nested events $A_n = \lbrace U < 1/n \rbrace$ on $U \sim \mathrm{Unif}(0,1)$, the marginal sum diverges harmonically ($\sum_{k=2}^{10000} P(A_k) = 8.7876 \to \infty$), yet $\bigcup_{n \ge M} A_n = A_M$ has probability $1/M \to 0$, yielding $\mathbb{P}(A_n \text{ i.o.}) = 0$ instead of $1$.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`BorelCantelliTailMathlib.lean`):** 12 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`BorelCantelliTailStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
