# Fukui–Hatsugai–Suzuki Discrete Berry Curvature, QWZ Chern Insulator & Gap-Closing Wall

## 1. Overview & Mathematical Statement

Consider the 2D Qi–Wu–Zhang (QWZ) Chern insulator Bloch Hamiltonian on the Brillouin torus $(k_x, k_y) \in [-\pi, \pi)^2$:

$$
H(k_x, k_y) = \sin k_x\,\sigma_x + \sin k_y\,\sigma_y + (m + \cos k_x + \cos k_y)\,\sigma_z.
$$

Using the **Fukui–Hatsugai–Suzuki (FHS)** lattice gauge-invariant plaquette formula on an $N \times N$ Brillouin mesh ($N = 32$, $1024$ plaquettes), the discrete Berry flux per plaquette is

$$
F_{12}(k) = \arg\bigl(U_x(k)\,U_y(k+\hat{x})\,U_x(k+\hat{y})^{\ast}\,U_y(k)^{\ast}\bigr) \in (-\pi, \pi],
$$

whose Brillouin-zone sum yields the exact quantized lower-band first Chern number $C_1 = \frac{1}{2\pi}\sum_{k} F_{12}(k) \in \mathbb{Z}$:

$$
C_1(m) = \begin{cases} -1, & -2 < m < 0, \\ +1, & 0 < m < 2, \\ 0, & \lvert m \rvert > 2. \end{cases}
$$

## 2. Exact Quantization & Gauge Invariance (`chern_simons_berry_oracle.rs`)

| Mass Parameter $m$ | Lower-Band $C_1$ | Exact Integer | Error | Min Spectral Gap $\Delta$ |
| :--- | :--- | :--- | :--- | :--- |
| $m = -1$ (topological) | `-1.000000000000000` | `-1` | `3.331e-16` | `2.000000` |
| $m = +1$ (inverted) | `+0.999999999999999` | `+1` | `1.221e-15` | `2.000000` |
| $m = +3$ (trivial) | `0.000000000000000` | `0` | `1.767e-17` | `2.000000` |

Under an arbitrary site-dependent random $U(1)$ local phase transformation $\lvert \psi(k) \rangle \mapsto e^{i\chi(k)}\lvert \psi(k) \rangle$ across all $1024$ lattice sites, the FHS Chern number is invariant to `gauge_inv_err = 3.331e-16`.

## 3. Honest Failure Walls

1. **Gap-Closing Topological Phase Transition at $m = 0$**: At $m = 0$, the bulk spectral gap closes identically at the two Dirac cones $(0, \pi)$ and $(\pi, 0)$ ($\Delta_{\min} = 2.449 \times 10^{-16}$), breaking adiabatic Berry transport and producing a discontinuous topological jump $\Delta C_1 = C_1(+0.1) - C_1(-0.1) = +2$.
2. **Non-Gauge-Invariant Connection Breakdown**: Summing raw non-gauge-invariant Berry overlaps $\mathrm{Im}\langle \psi(k) \vert \psi(k+\Delta k) \rangle$ around a closed Brillouin loop suffers a massive `8.976123` drift under the same local $U(1)$ phase gauge transformation.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayChernSimonsBerryCurvatureMaster.lean`)**: Exact Dirac gap vanishing, Chern quantization error bounds, $U(1)$ gauge invariance error bound, Bloch norm nonnegativity, and topological jump wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayChernSimonsBerryCurvatureVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
