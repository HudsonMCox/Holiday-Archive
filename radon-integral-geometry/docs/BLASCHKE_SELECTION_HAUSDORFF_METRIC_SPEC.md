# Hausdorff Metric, Support-Function $L^\infty$ Isometry, Blaschke Convergence & Staircase Perimeter Boundary Analysis

## 1. Domain & Frontier Problem
On the space $\mathcal{K}^d$ of nonempty compact convex bodies in $\mathbb{R}^d$, the Hausdorff metric $d_H(K, L)$ is isometric to the $L^\infty(S^{d-1})$ norm between Minkowski support functions $h_K(u) = \sup_{x \in K} \langle x, u \rangle$:

$$
d_H(K, L) = \sup_{u \in S^{d-1}} \lvert h_K(u) - h_L(u) \rvert.
$$

Blaschke's selection theorem guarantees compactness of bounded families in $(\mathcal{K}^d, d_H)$, enabling variational integral geometry and Radon convex-body reconstruction. Yet two sharp boundary counterexamples bound naive applications: (a) the directed Hausdorff semidistance $\vec{d}(A \to B)$ is strictly asymmetric ($\vec{d}(A \to B) = 0$ while $\vec{d}(B \to A) = 1$), and (b) for non-convex curves such as $n$-step diagonal staircases, $d_H \to 0$ fails to control perimeter, locking a permanent $\sqrt{2} - 1 \approx 41.421\%$ arc-length excess.

## 2. Exact Pure-Rust Numerical Oracle (`hausdorff_blaschke_metric_oracle.rs`)
- **Disk vs. Square Support Isometry:** $d_H(B_2^2, Q^2) = \sqrt{2} - 1 = 0.414213562373$ verified to `err = 0.000e0` on a $3840$-angle exact grid.
- **Quadratic Blaschke Polygon Rate $O(n^{-2})$:** Inscribed regular $n$-gons $P_n \to B_2^2$ achieve exact $d_H(B_2^2, P_n) = 1 - \cos(\pi/n)$ with `max_err = 2.220e-16` and ratio $d_H(P_6)/d_H(P_{96}) = 250.23\times$ (asymptotic $16^2 = 256\times$).
- **Metric Triangle Inequality:** $d_H(P_6, Q^2) = 0.500000000 \le d_H(P_6, B_2^2) + d_H(B_2^2, Q^2) = 0.548188159$ with strict positive slack $0.048188159$.
- **boundary counterexample A (Directed Asymmetry):** For $A = \lbrace (0, 0) \rbrace \subset B_1(0)$, $\vec{d}(A \to B) = 0.0$ while $\vec{d}(B \to A) = 1.0$ (asymmetry gap $1.0$).
- **boundary counterexample B (Staircase Perimeter Non-Convergence):** At $n = 1000$ steps, $d_H = 3.536 \times 10^{-4} \to 0$ yet perimeter remains $2.0$ vs. $\sqrt{2}$ ($41.421\%$ permanent excess).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`BlaschkeSelectionHausdorffMetricMathlib.lean`):** 8 machine-checked theorems covering support-function symmetry, triangle inequality, Minkowski additivity, positive homogeneity, quadratic polygon scaling, and both boundary counterexamples (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`BlaschkeSelectionHausdorffMetricStandalone.lean`):** 18 theorems (15 algebraic invariants + 3 SOS PSD certificates of dimensions $10\times 10$, $8\times 8$, $6\times 6$).
