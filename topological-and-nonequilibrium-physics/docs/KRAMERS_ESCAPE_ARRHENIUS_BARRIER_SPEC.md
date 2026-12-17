# Kramers–Arrhenius Double-Well Barrier Escape, Pontryagin MFPT & Low-Barrier High-T Wall

## 1. Overview & Mathematical Statement

Consider overdamped Brownian motion in the symmetric double-well potential

$$
U(x) = \frac{1}{4}(x^2 - 1)^2,
$$

with minima at $x_{\pm} = \pm 1$ ($U(\pm 1) = 0$, curvature $U''(\pm 1) = 2$) and saddle barrier at $x_0 = 0$ ($U(0) = \Delta U = \frac{1}{4}$, curvature $\lvert U''(0) \rvert = 1$).

In the high-barrier regime $\Delta U / T \gg 1$, the **Eyring–Kramers escape rate** from $x = -1$ across $x = 0$ is

$$
k_{\mathrm{Kramers}}(T) = \frac{\sqrt{U''(-1)\,\lvert U''(0) \rvert}}{2\pi}\,e^{-\Delta U / T} = \frac{\sqrt{2}}{2\pi}\,e^{-1/(4T)},
$$

which asymptotically matches the inverse of the exact 1D **Pontryagin Mean First Passage Time** integral

$$
\tau_{\mathrm{MFPT}}(T) = \frac{1}{T} \int_{-1}^{1} e^{U(y)/T} \left(\int_{-\infty}^{y} e^{-U(z)/T}\,dz\right) dy.
$$

## 2. Numerical Verification (`kramers_arrhenius_barrier_oracle.rs`)

| Barrier Ratio $\Delta U / T$ | Temperature $T$ | Exact $1/\tau_{\mathrm{MFPT}}$ | Kramers $k_{\mathrm{Kramers}}$ | Relative Error |
| :--- | :--- | :--- | :--- | :--- |
| $10$ | `0.025` | `9.793516873e-6` | `1.021857438e-5` | `4.340%` |
| $20$ | `0.0125` | `4.548257096e-10` | `4.639225591e-10` | `2.000%` |

The Arrhenius activation slope $-\Delta \ln k / \Delta (1/T)$ reproduces $\Delta U = 0.25$ to `5.551e-17` (Kramers) and `5.671e-4` (exact Pontryagin MFPT).

## 3. Honest Failure Wall: Low-Barrier High-Temperature Breakdown ($T = 5.0$)

At $T = 5.0$ ($\Delta U / T = 1/20 \ll 1$), thermal diffusion dominates and the harmonic saddle-point Laplace approximation saturates at the fixed prefactor $\sqrt{2}/(2\pi) \approx 0.225$, predicting $k_{\mathrm{Kramers}} = 0.214101843$ versus exact $k_{\mathrm{exact}} = 1.130714052$ — an **81.06% breakdown**.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayKramersEscapeArrheniusBarrierMaster.lean`)**: Exact potential nonnegativity, even symmetry, first & second `HasDerivAt` curvature proofs, Arrhenius slope bounds, and low-barrier breakdown wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayKramersEscapeArrheniusBarrierVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
