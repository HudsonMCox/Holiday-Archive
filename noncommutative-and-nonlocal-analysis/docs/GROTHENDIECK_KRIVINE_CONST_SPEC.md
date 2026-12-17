# Grothendieck's Inequality, Krivine Constant & Signed Cut-Relaxation Integrality Gap Wall

## 1. Domain & Frontier Problem
Grothendieck's inequality asserts the existence of a universal dimension-independent constant $K_G^{\mathbb{R}} \le \frac{\pi}{2\ln(1+\sqrt{2})} \approx 1.7822$ bounding the Hilbert-space SDP relaxation of any real bilinear form against its discrete $\lbrace -1, +1 \rbrace$ cut optimum:

$$
\sup_{\lVert u_i \rVert = \lVert v_j \rVert = 1} \left\lvert \sum_{i,j} A_{ij} \langle u_i, v_j \rangle \right\rvert \le K_G^{\mathbb{R}} \max_{x_i, y_j \in \lbrace -1, +1 \rbrace} \left\lvert \sum_{i,j} A_{ij} x_i y_j \right\rvert.
$$

While nonnegative matrices achieve exact integrality ratio $1.0$, signed matrices such as the $2\times 2$ Hadamard/CHSH form exhibit a strict $\sqrt{2}$ integrality gap, refuting naive $K = 1$ relaxation tightness.

## 2. Exact Pure-Rust Numerical Oracle (`grothendieck_krivine_oracle.rs`)
- **Signed CHSH Matrix $`A = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}`$:** Exhaustive enumeration over all $16$ $\pm 1$ assignments gives `opt_cut = 2`, while 2D unit vectors achieve `SDP = 2*sqrt(2) = 2.828427` — exact ratio $\sqrt{2}$ (`err = 2.220e-16`), strictly inside Krivine's bound `1.782214` (`margin = 0.368`).
- **Positive Control & Honest Failure Wall:** Nonnegative $A_{\mathrm{pos}}$ has exact ratio `1.0000`, whereas signed $A$ exceeds the discrete cut by `+41.421%`.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayGrothendieckKrivineConstMaster.lean`):** 16 machine-checked theorems including exact proof of `gk_cut_sq_le_four` and Cauchy–Schwarz unit-vector bound `gk_unit_inner_cauchy` (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayGrothendieckKrivineConstVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
