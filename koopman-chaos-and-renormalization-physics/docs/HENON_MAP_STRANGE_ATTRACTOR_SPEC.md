# Hénon 2D Dissipative Strange Attractor, Kaplan–Yorke Dimension & Basin-Escape Boundary Analysis

## 1. Overview & Mathematical Statement

The **Hénon diffeomorphism** $(x_{n+1}, y_{n+1}) = (1 - a x_n^2 + y_n,\; b x_n)$ at canonical parameters $a = 1.4, b = 0.3$ is globally invertible with exact constant Jacobian determinant $\det J(x, y) \equiv -b = -0.3$. Uniform phase-space contraction enforces the exact Liouville Lyapunov sum identity

$$
\lambda_1 + \lambda_2 = \ln\lvert b \rvert = \ln(0.3) = -1.203972804326,
$$

yielding chaotic stretching $\lambda_1 > 0$, stronger contraction $\lambda_2 < 0$, and fractal **Kaplan–Yorke dimension** $D_{\mathrm{KY}} = 1 + \frac{\lambda_1}{\lvert \lambda_2 \rvert} \in (1, 2)$.

## 2. Numerical Verification (`henon_attractor_dissipative_oracle.rs`)

- **Algebraic Invertibility & Constant Jacobian ($2{,}000$ attractor steps)**: `invertibility_err = 5.274e-16`, `det_J_err = 0.000e0`, fixed-point residual `1.110e-16`.
- **Benettin QR Lyapunov Spectrum ($50{,}000$ steps)**: $\lambda_1 = 0.418657$, $\lambda_2 = -1.622629$, Liouville sum error `6.883e-15`, fractal dimension $D_{\mathrm{KY}} = 1.258011$.

## 3. Boundary Conditions and Counterexamples

1. **Unbounded Basin Escape**: Initializing outside the Hénon trapping basin at $(x_0, y_0) = (2.0, 0.0)$ sends $x_1 = -4.6$ and escapes past $10^{12}$ (`|x_5| = 4.016e12`) in just **5 iterations**.
2. **Conservative Limit ($b = 1$)**: At $\lvert \det J \rvert = 1$, $\lambda_1 + \lambda_2 = \ln 1 = 0$, eliminating volume contraction and destroying strange attractors.

- **Mathlib4 Master (`HenonMapStrangeAttractorMathlib.lean`)**: Exact constant Jacobian determinant, algebraic inverse identities, quadratic `HasDerivAt`, Liouville error bound, and basin-escape wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HenonMapStrangeAttractorStandalone.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` SOS certificates.
