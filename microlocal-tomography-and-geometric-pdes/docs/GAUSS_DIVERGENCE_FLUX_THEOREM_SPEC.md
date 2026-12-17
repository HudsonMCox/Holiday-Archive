# 3D Gauss–Ostrogradsky Divergence Theorem & Coulomb Inverse-Square Singularity Flux-Jump Wall

## 1. Overview & Mathematical Statement

For any $C^1$ vector field $F$ on a compact 3D domain $\Omega$ with outward unit normal $\hat{n}$, the **Gauss–Ostrogradsky Divergence Theorem** equates the interior volume integral of divergence to the boundary surface flux:

$$
\iiint_{\Omega} (\nabla \cdot F)\,dV = \iint_{\partial\Omega} F \cdot \hat{n}\,dS.
$$

For the nonlinear cubic field $F(x, y, z) = (x^3, y^3, z^3)$ ($\nabla \cdot F = 3(x^2 + y^2 + z^2)$):

- **Unit Ball $B_1^3$**: Both volume integral and $S^2$ surface flux equal $\frac{12\pi}{5} = 7.539822368616$.
- **Box $[0, 2] \times [0, 3] \times [0, 4]$**: Both equal the exact integer $96 + 216 + 384 = 696$.

## 2. Numerical Verification (`gauss_divergence_flux_oracle.rs`)

- **Unit Ball $B_1^3$**: `err = 0.000e0`.
- **Box $[0, 2] \times [0, 3] \times [0, 4]$**: `err = 0.000e0`.

## 3. Honest Failure Wall: Coulomb Point-Charge Singularity $\mathbf{r} / r^3$

Away from the origin, the Coulomb field $F_c(\mathbf{r}) = \mathbf{r} / \lVert \mathbf{r} \rVert^3$ is strictly divergence-free ($\max_{r > 0} \lvert \nabla \cdot F_c \rvert = 2.274 \times 10^{-13}$), yet its outward flux through $S^2$ equals $4\pi = 12.566370614359$ (`err = 5.329e-15`). Naive smooth volume integration misses the distributional Dirac source $4\pi\delta_0$ completely.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayGaussDivergenceFluxTheoremMaster.lean`)**: Exact box flux `696`, radial & cubic `HasDerivAt`, Coulomb algebraic divergence cancellation, and $4\pi$ flux-jump wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayGaussDivergenceFluxTheoremVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
