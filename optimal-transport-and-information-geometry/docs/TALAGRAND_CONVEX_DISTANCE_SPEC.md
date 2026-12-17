# Talagrand's Convex Distance Inequality on $\lbrace 0, 1 \rbrace^{10}$ & Non-Convex Parity Wall

## 1. Domain & Frontier Problem
Talagrand's convex distance inequality sharpens concentration of product measures by replacing Hamming distance with the convex-hull distance $d_T(x, A) = \sup_{\lVert \alpha \rVert_2 = 1} \inf_{y \in A} \sum_{x_i \ne y_i} \alpha_i$, guaranteeing universally

$$
\mathbb{E}\!\left[\exp\!\left(\frac{d_T(X, A)^2}{4}\right)\right] \cdot \mathbb{P}(A) \le 1.
$$

For the monotone down-set $A = \lbrace x \in \lbrace 0, 1 \rbrace^{10} : \sum x_i \le 3 \rbrace$, Cauchy–Schwarz gives exact $d_T(x, A) = (k - 3)/\sqrt{k}$ ($k > 3$). For non-convex alternating sets such as XOR parity $B$, every outside point sits at Hamming distance $1$, capping $d_T(x, B) \le 1$ everywhere.

## 2. Exact Pure-Rust Numerical Oracle (`talagrand_convex_dist_oracle.rs`)
Exhaustive enumeration over all $2^{10} = 1024$ states:
- **Talagrand Product Bound:** $\mathbb{P}(A) = 176/1024 = 11/64$, $\mathbb{E}[e^{d_T^2/4}] = 1.322517$, exact product `0.227308 <= 1.0`. Max $d_T(1^{10}, A) = 7/\sqrt{10} = 2.213594$ (`err = 0.000e0`).
- **Honest Failure Wall (Non-Convex Parity Set $B$):** $\mathbb{P}(B) = 0.50$, yet $d_T(x, B) \le 1.0$ globally (`> 2.2x` capped below $d_T(1^{10}, A)$).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayTalagrandConvexDistanceMaster.lean`):** 16 machine-checked theorems including strict monotonicity of $(k - 3)^2/k$ for $k \ge 3$ and the non-convex parity cap wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayTalagrandConvexDistanceVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
