# Gauss Arithmetic-Geometric Mean (AGM), Elliptic Integral $K(k)$ & Nonlinear Pendulum

## 1. Domain & Governing Mathematics

Starting from $(a_0, b_0) = (1, k')$ with complementary modulus $k' = \sqrt{1 - k^2} \in (0, 1]$, the Gauss Arithmetic-Geometric Mean (AGM) iteration

$$
a_{n+1} = \frac{a_n + b_n}{2}, \qquad b_{n+1} = \sqrt{a_n b_n}
$$

satisfies the exact algebraic gap-squaring identity

$$
a_{n+1}^2 - b_{n+1}^2 = \left(\frac{a_n - b_n}{2}\right)^2,
$$

yielding quadratic convergence ($4$--$5$ iterations to IEEE-754 double precision) to the common limit $M(1, k')$. By Gauss's Landen transformation theorem, the complete elliptic integral of the first kind equals

$$
K(k) = \int_0^{\pi/2} \frac{d\phi}{\sqrt{1 - k^2 \sin^2 \phi}} = \frac{\pi}{2 M(1, k')}.
$$

For a nonlinear physical pendulum released from amplitude $\theta_0 \in (0, \pi)$ with modulus $k = \sin(\theta_0 / 2)$, the exact period dilation over the linearized small-angle period $T_{\mathrm{lin}} = 2\pi\sqrt{L/g}$ is

$$
\frac{T(\theta_0)}{T_{\mathrm{lin}}} = \frac{2}{\pi} K\!\left(\sin\frac{\theta_0}{2}\right) = \frac{1}{M\!\left(1, \cos(\theta_0 / 2)\right)}.
$$

## 2. Pure-Rust Numerical Oracle & Honest Homoclinic Separatrix Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Right-Angle Pendulum ($\theta_0 = 90^\circ$, $k = 1/\sqrt{2}$) | 4-step AGM vs. quadrature error | $K_{\mathrm{AGM}} = 1.85407467730137$, err $= 2.89 \times 10^{-15}$ |
| Right-Angle Period Dilation | $T / T_{\mathrm{lin}}$ | $1.180341$ ($+18.03\%$ nonlinear dilation) |
| Near-Separatrix Pendulum ($\theta_0 = 170^\circ$) | 5-step AGM vs. quadrature error | $K_{\mathrm{AGM}} = 3.831741999784$, err $= 3.11 \times 10^{-15}$, $T / T_{\mathrm{lin}} = 2.4394\times$ |
| Honest Homoclinic Separatrix Wall ($k' = 10^{-6}$) | Logarithmic blow-up at inverted equilibrium | $T / T_{\mathrm{lin}} = 9.6778\times \to +\infty$ as $k' \to 0^+$ |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayGaussAgmEllipticMaster.lean`):** Formal real-analysis proofs of the AGM gap-squaring identity, AM-GM inequality, monotone contraction, scale homogeneity, Landen step nonnegativity, derivative identity, and refutations of isochronicity at $\theta_0 = 90^\circ$ (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayGaussAgmEllipticVerified.lean`):** Pure kernel-checked scaled integer AGM and pendulum theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
