# Riemann-Hurwitz Ramification Formula, Fermat Degree-Genus Law & Nodal Wall

## Overview

This suite formally verifies the Riemann-Hurwitz ramification formula across hyperelliptic covers ($g = 0, \dots, 8$), smooth Fermat curves $x^n + y^n = z^n$ ($n = 1, \dots, 12$), and unramified étale covers of elliptic curves, contrasted with two exact topological **honest failure walls**: the odd-ramification parity obstruction on $\mathbb{P}^1$ and the nodal plane cubic $y^2 = x^2(x + 1)$ where an ordinary double point drops geometric genus below arithmetic genus by $\delta = 1$.

## Mathematical Formulation

For a non-constant degree-$d$ branched covering $\pi : X \to Y$ of smooth compact Riemann surfaces with ramification indices $e_P$:

$$
2 g_X - 2 = d(2 g_Y - 2) + \sum_{P \in X} (e_P - 1).
$$

1. **Hyperelliptic Covers ($d = 2, g_Y = 0, R = 2g + 2$)**: $2g_X - 2 = -4 + 2g + 2 = 2g - 2 \implies g_X = g$ (verified exactly for $g = 0, \dots, 8$).
2. **Smooth Fermat Curves ($d = n, g_Y = 0, R = n(n - 1)$)**: $2g_X - 2 = -2n + n(n-1) = (n-1)(n-2) - 2 \implies g_X = \frac{(n-1)(n-2)}{2}$ (verified for $n = 1, \dots, 12$).
3. **Unramified Étale Torus Covers ($g_Y = 1, R = 0$)**: $g_X = 1$ for every degree $d = 1, \dots, 10$.
4. **Honest Failure Wall A (Odd Ramification Parity)**: $d = 2, g_Y = 0, R = 1$ yields $2g_X - 2 = -3$ (odd!), topologically impossible for any compact surface.
5. **Honest Failure Wall B (Nodal Cubic $y^2 = x^2(x+1)$)**: smooth degree-genus gives $p_a = 1$, yet rational parameterization $x = t^2 - 1, y = t(t^2 - 1)$ certifies normalization $\mathbb{P}^1$ with geometric genus $p_g = p_a - \delta = 0$.

## Pure-Rust (`-O`) Exact Integer Oracle Summary

| Metric | Exact `i64` Value | Expected | Status |
| :--- | :--- | :--- | :--- |
| Hyperelliptic covers verified ($g=0 \dots 8$) | $9 / 9$ | exact $g_X = g$ | PASS |
| Fermat RH vs degree-genus ($n=1 \dots 12$) | $12 / 12$ | exact $(n-1)(n-2)/2$ | PASS |
| Unramified elliptic covers ($d=1 \dots 10$) | $10 / 10$ | exact $g_X = 1$ | PASS |
| Wall A: odd ramification $2g_X - 2$ | $-3$ (odd) | rejected (`None`) | WALL A VERIFIED |
| Wall B: nodal cubic $p_a$ vs $p_g$ | $1$ vs $0$ ($\delta = 1$) | rational param exact | WALL B VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`RiemannHurwitzBranchingMathlib.lean`)**: 16 theorems (hyperelliptic/Fermat/étale algebraic identities, rational nodal parameterization, parity obstruction, derivative identity, and wall disproofs).
- **Standalone Zero-Mathlib (`RiemannHurwitzBranchingStandalone.lean`)**: 18 theorems (15 core exact integer theorems + 3 live Holiday SOS certificates: `10x10` Riemann-Hurwitz ramification, `8x8` Fermat degree-genus, `6x6` nodal normalization delta).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
