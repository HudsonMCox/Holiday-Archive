# Loomis–Whitney 3D Projection Volume Inequality, Gaussian Brascamp–Lieb & Missing-Projection Wall

## 1. Domain & Frontier Problem
The Loomis–Whitney inequality controls a 3D body's volume strictly from its three orthogonal 2D coordinate projections (axis-aligned X-ray shadows):

$$
\operatorname{Vol}(K)^2 \le A_{xy}(K) \, A_{yz}(K) \, A_{zx}(K).
$$

It is the geometric special case ($p_i = 1/2$) of the Brascamp–Lieb multilinear integral inequality, whose optimal constant $C_{\mathrm{BL}} = 1$ is saturated simultaneously by axis-aligned boxes and isotropic Gaussians. Dropping even a single coordinate shadow destroys boundedness completely: arbitrarily long cylinders maintain constant $A_{xy} = 1$ while $\operatorname{Vol} \to \infty$.

## 2. Exact Pure-Rust Numerical Oracle (`brascamp_lieb_loomis_oracle.rs`)
- **Loomis–Whitney Ratio $\operatorname{Vol}^2 / (A_{xy} A_{yz} A_{zx})$:**
  - Box $[0,2]\times[0,3]\times[0,5]$: exact saturation `1.000000000` ($30^2 = 6 \cdot 15 \cdot 10 = 900$).
  - Unit 3-ball $B^3$: $16 / (9\pi) = 0.565884242 < 1$ (`err = 1.110e-16`).
  - Unit $L^1$ octahedron: $2/9 = 0.222222222 < 1$ (`err = 0.000e0`).
- **Gaussian Brascamp–Lieb Equality:** Numerical integration verifies $\mathrm{LHS} = \mathrm{RHS} = \pi^{3/2} = 5.568327996832$ to `err = 7.105e-15`.
- **Honest Failure Wall (Missing-Projection Cylinder):** At $L = 1000$ with fixed $A_{xy} = 1$, $\operatorname{Vol}^2 / A_{xy}^2 = 10^6 \to \infty$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayBrascampLiebLoomisWhitneyMaster.lean`):** 16 machine-checked theorems covering box saturation, scale homogeneity, Gaussian Brascamp–Lieb quadratic exponent balance, and the missing-projection cylinder wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayBrascampLiebLoomisWhitneyVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
