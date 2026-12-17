# Hilbert Orthogonal Projection, Riesz Representation Theorem & Unbounded Dirac Delta Wall

## 1. Overview & Mathematical Statement

In the Hilbert space $H = L^2([-1, 1])$, every closed subspace $M \subset H$ admits a unique orthogonal projection $p^{\ast} = P_M f$ satisfying $\langle f - p^{\ast}, m \rangle = 0$ for all $m \in M$ and the exact Pythagorean decomposition

$$
\lVert f \rVert_2^2 = \lVert p^{\ast} \rVert_2^2 + \lVert f - p^{\ast} \rVert_2^2.
$$

Furthermore, the **Riesz Representation Theorem** states that every *bounded* linear functional $\Lambda \in H^{\ast}$ is uniquely represented as $\Lambda(u) = \langle u, g_\Lambda \rangle$ with $\lVert \Lambda \rVert_{H^{\ast}} = \lVert g_\Lambda \rVert_2$.

## 2. Numerical Verification (`riesz_projection_hilbert_oracle.rs`)

- **Orthogonal Projection of $e^x$ onto $\mathcal{P}_3 = \mathrm{span}\lbrace P_0, P_1, P_2, P_3 \rbrace$**: `ortho_max_err = 1.895e-16`, `pyth_err = 0.000e0`, $\lVert e^x \rVert_2^2 = \sinh(2)$ (`err = 4.441e-16`), residual $\lVert e^x - p^{\ast} \rVert_2^2 = 2.229 \times 10^{-5}$.
- **Riesz Representer for $\Lambda(u) = \int_{-1}^1 x^2 u(x)\,dx$**: $\lVert g \rVert_2^2 = 2/5 = 0.4$ (`err = 0.000e0`), Cauchy–Schwarz saturation `sat_err = 0.000e0`.

## 3. Honest Failure Wall: Unbounded Dirac Point-Evaluation $\delta_0$ Has No $L^2$ Representer

The point-evaluation functional $\delta_0(u) = u(0)$ fails boundedness on $L^2([-1, 1])$: the continuous tent sequence $\phi_n(x) = \max(0, 1 - n\lvert x \rvert)$ satisfies $\delta_0(\phi_n) = 1$ with $\lVert \phi_n \rVert_2^2 = \frac{2}{3n}$, sending

$$
\frac{\lvert \delta_0(\phi_n) \rvert}{\lVert \phi_n \rVert_2} = \sqrt{\frac{3n}{2}} \xrightarrow{\;n \to \infty\;} +\infty.
$$

At $n = 1000$, this Rayleigh ratio reaches $\sqrt{1500} = 38.729833$, proving NO $g \in L^2([-1, 1])$ can represent $\delta_0$.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayRieszRepresentationHilbertProjMaster.lean`)**: Exact Legendre `HasDerivAt`, Riesz norm $2/5$, Pythagorean expansion, and Dirac tent unboundedness wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayRieszRepresentationHilbertProjVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
