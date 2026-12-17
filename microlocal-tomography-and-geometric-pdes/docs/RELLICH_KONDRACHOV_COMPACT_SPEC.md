# Rellich–Kondrachov Compact Embedding $H^1_0([0, \pi]) \hookrightarrow L^2([0, \pi])$ and Non-Compact Domain Boundary

## 1. Mathematical Overview

The **Rellich–Kondrachov Theorem** proves that on a bounded domain $\Omega$, the Sobolev space $H^1_0(\Omega)$ embeds compactly into $L^2(\Omega)$. On $[0, \pi]$, Dirichlet sine expansions give the uniform tail estimate $\sum_{k > N} \lvert c_k \rvert^2 \le \frac{1}{(N+1)^2} \lVert u' \rVert_{L^2}^2$, certifying total boundedness of every $H^1_0$-bounded family in $L^2$.

## 2. Numerical Verification (`rellich_kondrachov_compact_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Dirichlet sine series of $u(x) = x(\pi - x)$ on $[0, \pi]$ | $\lVert u \rVert_{L^2}^2 = \pi^5/30$, $\lVert u' \rVert_{L^2}^2 = \pi^3/3$; tail $N = 50$ strictly below $\lVert u' \rVert_{L^2}^2 / 51^2$ | `l2_err = 3.20e-14`, `h1_err = 2.12e-10`, `tail50 = 3.25e-9 <= 3.97e-3` | PASS |
| Non-compact $\mathbb{R}$ translating bumps $u_n(x) = \sin^2(\pi(x - 2n))\mathbf{1}_{[2n, 2n+1]}$ | Constant $H^1$ norm ($\lVert \phi \rVert_{L^2}^2 = 3/8$) yet $\lVert u_m - u_n \rVert_{L^2} = \sqrt{3}/2 \approx 0.866025$ for all $m \neq n$ | `bump_l2_err = 9.99e-16`, `escape_sep = 0.866025` | PASS |

## 3. Boundary Conditions and Counterexamples

Boundedness of the domain $\Omega$ is essential for compactness: on unbounded $\mathbb{R}$, translating copies $u_n(x) = \phi(x - 2n)$ of a fixed $C^1$ bump stay uniformly bounded in $H^1(\mathbb{R})$ while maintaining constant pairwise $L^2$ distance $\sqrt{2}\lVert \phi \rVert_{L^2} = \sqrt{3}/2 > 0$, precluding any $L^2$-convergent subsequence.

## 4. Formal Verification Summary

- **Mathlib4 (`RellichKondrachovCompactMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`RellichKondrachovCompactStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
