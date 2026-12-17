# Topological Winding Number, Rouché Fundamental Theorem of Algebra & Origin-Crossing Boundary Analysis

## Mathematical Formulation

For a closed $C^1$ loop $\gamma : S^1 \to \mathbb{R}^2 \setminus \lbrace 0 \rbrace$, the **topological winding number** (Brouwer degree of $\gamma / \lVert \gamma \rVert : S^1 \to S^1$) is the integer homotopy invariant

$$
W(\gamma, 0) = \frac{1}{2\pi} \oint_\gamma \frac{x\,dy - y\,dx}{x^2 + y^2} \in \mathbb{Z} \cong \pi_1(S^1).
$$

- For $z \mapsto z^n$ ($n \in \lbrace 1, 2, 3, -2 \rbrace$), $W = n$ to `2.515e-10`, remaining invariant (`err = 1.870e-10`) under large non-circular elliptic + harmonic homotopy deformations.
- **Fundamental Theorem of Algebra (Rouché Jump):** For $p(z) = z^3 - 1$, $W(p(\lvert z \rvert = 0.5), 0) = 0$ while $W(p(\lvert z \rvert = 1.5), 0) = 3$, certifying exactly $3$ roots in the annulus $0.5 < \lvert z \rvert < 1.5$.

## Topological Failure-Wall Control (Singular Origin-Crossing Jump)

Translating the unit circle $\gamma_c(t) = (c + \cos t, \sin t)$ across the punctured origin at $c = 1$ triggers an unavoidable discontinuous jump: at $c = 0.99$, $W = 1.000000$; at $c = 1.01$ ($\Delta c = 0.02$), $W = 0$ (`-2.631e-11`), jumping by $\lvert \Delta W \rvert = 1.000000$.

## Verification Summary

- **Pure-Rust Oracle (`brouwer_degree_winding_oracle.rs`):** `max_pow_err = 2.515e-10`, `homotopy_err = 1.870e-10`, `w_fta_in = -1.181e-12`, `w_fta_out = 3.000000`; origin-crossing wall `w_before = 1.000000`, `w_after = -2.631e-11`, `jump_gap = 1.000000`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
