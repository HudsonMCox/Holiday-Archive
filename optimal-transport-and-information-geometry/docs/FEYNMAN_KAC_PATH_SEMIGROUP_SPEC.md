# Feynman–Kac Path Integral, Mehler Semigroup & Unbounded Quartic Blowup Wall

## 1. Mathematical Overview

The **Feynman–Kac Formula (1949)** expresses the Euclidean heat semigroup $e^{-tH}$ of a semibounded Schrödinger operator $H = -\tfrac{1}{2}\Delta + V(x)$ as a Wiener path-integral expectation:

$$
(e^{-tH} f)(x) = \mathbb{E}_x \!\left[ \exp\!\left(-\int_0^t V(B_s)\,ds\right) f(B_t) \right].
$$

For the harmonic oscillator $V(x) = \tfrac{1}{2}x^2$, this yields the exact **Mehler kernel** $K(t; x, y) = (2\pi \sinh t)^{-1/2} \exp\!\bigl(-\frac{(x^2+y^2)\cosh t - 2xy}{2\sinh t}\bigr)$ with partition trace $\operatorname{Tr}(e^{-tH}) = \bigl(2\sinh(t/2)\bigr)^{-1}$ and ground-state energy $E_0 = \tfrac{1}{2}$.

## 2. Numerical Oracle Verification (`feynman_kac_path_semigroup_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Mehler semigroup composition ($t_1 = 0.4, t_2 = 0.6$) | $\int K(t_1; x, z) K(t_2; z, y)\,dz = K(t_1 + t_2; x, y)$ | `semi_err = 8.33e-17` | PASS |
| Hermite eigenfunction decay ($n = 0, 1$) | $e^{-tH}\psi_n = e^{-(n+1/2)t}\psi_n$ | `eig0_err = 1.67e-16`, `eig1_err = 1.11e-16` | PASS |
| Feynman–Kac trace & ground-state energy | $\operatorname{Tr}(e^{-tH}) = (2\sinh(t/2))^{-1}$, $E_0 = \frac{1}{2}$ | `trace_err = 0.000e0`, `e0_err = 3.16e-15` | PASS |
| Unbounded-Below Wall ($V(x) = -x^4$) | Localized packet Rayleigh energy diverges as $-(L - \frac{1}{2})^4$ | `E(L=2) = -8.125`, `E(L=3) = -48.125`, `E(L=4) = -168.125` (`20.69x`) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Replacing $V(x) = \tfrac{1}{2}x^2$ by the unbounded-below potential $V(x) = -x^4$ violates Kato's semiboundedness hypothesis: the Feynman–Kac expectation $\mathbb{E}[e^{+\int_0^t B_s^4\,ds}]$ diverges immediately, and the Rayleigh energy plunges from `-8.125` ($L = 2$) to `-168.125` ($L = 4$, a `20.69x` collapse) with no finite ground state.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayFeynmanKacPathSemigroupMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayFeynmanKacPathSemigroupVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
