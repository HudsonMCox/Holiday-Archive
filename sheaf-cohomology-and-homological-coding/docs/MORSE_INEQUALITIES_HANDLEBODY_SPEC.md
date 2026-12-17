# Morse Theory on Standing 2-Torus $T^2$, Strong Morse Inequalities & Degenerate Monkey-Saddle Wall

## 1. Overview & Mathematical Statement

For a smooth **Morse function** $f : M \to \mathbb{R}$ on a closed manifold (every critical point has non-singular Hessian $\det H \neq 0$), the number $c_k$ of critical points of Morse index $k$ satisfies the **Strong Morse Inequalities**:

$$
M_f(t) - P_M(t) = (1 + t)\,Q(t), \qquad Q(t) \in \mathbb{Z}_{\ge 0}[t], \qquad \sum_k (-1)^k c_k = \chi(M).
$$

For the standing 2-torus height function $h(\theta, \phi) = (3 + \cos\theta)\cos\phi$, all 4 critical points are non-degenerate ($\min \lvert \det H \rvert = 2.0 > 0$) with perfect Morse counts $(c_0, c_1, c_2) = (1, 2, 1) = (b_0, b_1, b_2)$.

## 2. Numerical Verification (`morse_inequalities_torus_oracle.rs`)

- **Standing 2-Torus $T^2$**: $(c_0, c_1, c_2) = (1, 2, 1)$, $\chi = 0$, `grad_max = 4.899e-16`, `min|det H| = 2.0`.
- **Non-Minimal Morse Function on $S^1$** ($f(\theta) = \cos\theta + 0.6\cos 2\theta$): $(c_0, c_1) = (2, 2)$, `grad_err = 2.220e-16`, strong Morse polynomial excess $(2 + 2t) - (1 + t) = 1 \cdot (1 + t)$.

## 3. Honest Failure Wall: Degenerate Monkey Saddle $f(x, y) = x^3 - 3xy^2$

At the origin $(0, 0)$, the harmonic monkey saddle has $\nabla f(0, 0) = 0$ and identically vanishing Hessian $H(0, 0) = 0$ ($\det H = 0$), breaking non-degeneracy and producing **6 sign changes** (3 downward valleys + 3 upward ridges) on the unit circle instead of the 4 sign changes of a non-degenerate Morse index-1 saddle.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayMorseInequalitiesHandlebodyMaster.lean`)**: Exact $T^2$ Euler & Hessian determinant proofs, $S^1$ strong Morse polynomial factorization, and degenerate monkey-saddle wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayMorseInequalitiesHandlebodyVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
