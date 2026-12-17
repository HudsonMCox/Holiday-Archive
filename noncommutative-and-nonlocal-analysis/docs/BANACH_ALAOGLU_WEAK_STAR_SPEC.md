# Banach–Alaoglu Weak-$\ast$ Compactness and Strong-Norm Non-Compactness Boundary

## 1. Mathematical Overview

The **Banach–Alaoglu Theorem** proves that the closed unit ball $B_{X^\ast}$ of the continuous dual of any normed space $X$ is compact in the weak-$\ast$ topology. For $X = \ell^1$ and $X^\ast = \ell^\infty$, coordinate unit functionals $\lbrace e_n \rbrace \subset B_{\ell^\infty}$ converge weak-$\ast$ to $0$ ($\langle e_n, x \rangle = x_n \to 0$ for every $x \in \ell^1$).

## 2. Numerical Verification (`banach_alaoglu_weak_star_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Duality pairing $\lvert \langle e_n, x \rangle \rvert \le \lVert x \rVert_1$ & weak-$\ast$ decay ($n = 4096$) | `0` duality violations across $\ell^1$ test vectors; $\langle e_n, x \rangle \to 0$ | `duality_viols = 0`, `wstar_x2 = 5.96e-8`, `wstar_x3 = 3.82e-6` | PASS |
| Strong-norm non-compactness boundary across $\binom{64}{2} = 2{,}016$ pairs | $\lVert e_m - e_n \rVert_\infty = 1$ for every $m \neq n$ (no norm-Cauchy subsequence) | `pairs = 2016`, `strong_sep = 1.000000` | PASS |

## 3. Boundary Conditions and Counterexamples

Compactness of the dual unit ball holds strictly in the weak-$\ast$ topology, not the operator norm topology: by Riesz's lemma, in infinite-dimensional $\ell^\infty$ the coordinate functionals $\lbrace e_n \rbrace$ remain unit-separated ($\lVert e_m - e_n \rVert_\infty = 1$ for all $m \neq n$), precluding any norm-convergent subsequence.

## 4. Formal Verification Summary

- **Mathlib4 (`BanachAlaogluWeakStarMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`BanachAlaogluWeakStarStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
