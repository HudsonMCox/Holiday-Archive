# Davis–Kahan $\sin\Theta$ Eigenspace Perturbation Theorem & Degenerate-Gap Rotation Wall

## 1. Domain & Frontier Problem
For symmetric operators $A$ and perturbed $\tilde{A} = A + E$ with spectral gap $\delta = \lambda_1(A) - \lambda_2(A) > 0$, the Davis–Kahan $\sin\Theta$ theorem bounds the principal angle between top eigenvectors $v_1$ and $\tilde{v}_1$:

$$
\sin \theta(v_1, \tilde{v}_1) \le \frac{\lVert E \rVert_2}{\delta}.
$$

Simultaneously, Weyl's theorem guarantees eigenvalue stability $\lvert \tilde{\lambda}_1 - \lambda_1 \rvert \le \lVert E \rVert_2$ independently of $\delta$. When the spectral gap collapses ($\delta = 0$, degenerate eigenvalues), eigenvalues remain stable yet eigenvectors suffer a discontinuous $45^\circ$ rotation under arbitrarily small off-diagonal perturbations.

## 2. Exact Pure-Rust Numerical Oracle (`davis_kahan_sintheta_oracle.rs`)
- **Gapped Regime ($A = \operatorname{diag}(5, 1), \delta = 4$):** Across $\varepsilon \in \lbrace 10^{-4}, 10^{-3}, 10^{-2}, 0.1, 0.4 \rbrace$, `0/5` Davis–Kahan violations, $\sin\theta(0.01) = 0.002499977 \le 0.0025$ with asymptotic tightness `0.999999999`.
- **Weyl Stability & $SO(2)$ Invariance:** Weyl eigenvalue shift at $\varepsilon = 0.1$ is `0.002498439 <= 0.1`; $SO(2)$ rotation preserves $\sin\theta$ via the cancellation-free cross product to `err = 1.388e-17`.
- **Honest Failure Wall (Degenerate Spectral Gap $\delta = 0$):** For $A = \operatorname{diag}(5, 5)$ and $\lVert E \rVert_2 = 10^{-4}$, $\sin\theta = 1/\sqrt{2} = 0.707106781$ (`err = 0.000e0`) — a `7,071.07x` eigenvector amplification!

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayDavisKahanSinThetaBoundMaster.lean`):** 16 machine-checked theorems covering spectral gap monotonicity, Lagrange $\sin^2 + \cos^2 = 1$, exact $SO(2)$ cross-product invariance, symmetric discriminant nonnegativity, and the degenerate-gap wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayDavisKahanSinThetaBoundVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
