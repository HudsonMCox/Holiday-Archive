# 2D Sperner's Lemma Parity, 1D Borsuk–Ulam Antipodal Theorem & Illegal-Boundary Boundary Analysis

## 1. Domain & Frontier Problem
Sperner's lemma is the combinatorial backbone of Brouwer's fixed-point theorem: for any triangulation of the $2$-simplex $\Delta_2$ whose boundary vertices respect the Sperner coloring rule, double-counting interior and boundary $\lbrace 0, 1 \rbrace$-doors proves that the number of rainbow $\lbrace 0, 1, 2 \rbrace$-triangles has the exact same parity as the boundary $\lbrace 0, 1 \rbrace$-doors — always odd, hence at least $1$:

$$
\#(\text{rainbow triangles}) \equiv \#(\text{boundary } 0\text{-}1 \text{ doors}) \equiv 1 \pmod{2}.
$$

Its antipodal counterpart, the $1$D Borsuk–Ulam theorem on $S^1$, forces every continuous $f : S^1 \to \mathbb{R}$ to satisfy $f(\theta^\ast) = f(\theta^\ast + \pi)$ via oddness of $g(\theta) = f(\theta) - f(\theta + \pi)$. Violating the Sperner boundary condition or replacing oddness with an even function invalidates both existence guarantees.

## 2. Exact Pure-Rust Numerical Oracle (`sperner_borsuk_ulam_oracle.rs`)
- **2D Sperner Parity Across Grid Refinements:**
  - $N = 6$: `rainbow = 11` (odd), `doors = 5` (odd)
  - $N = 12$: `rainbow = 39` (odd), `doors = 11` (odd)
  - $N = 24$: `rainbow = 143` (odd), `doors = 23` (odd)
- **1D Borsuk–Ulam on $S^1$:** Odd difference $g(\theta) = f(\theta) - f(\theta + \pi)$ satisfies $g(\theta + \pi) + g(\theta) = 0$ to `err = 2.665e-15` with `antipodal_crossings = 1` (odd $\ge 1$).
- **boundary counterexamples:** (A) Violated 2-color boundary at $N = 12$ yields `rainbow = 0` (even parity collapse); (B) Strictly positive even function $h(\theta) = 2 + \cos(2\theta) \ge 1$ has `roots = 0`.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`BorsukUlamSpernerParityMathlib.lean`):** 14 machine-checked theorems including the general door-counting parity theorem `r + 2 * k = d -> r % 2 = d % 2`, odd-implies-existence, and both boundary counterexamples (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`BorsukUlamSpernerParityStandalone.lean`):** 18+ theorems (15 combinatorial invariants + 3 SOS PSD certificates).
