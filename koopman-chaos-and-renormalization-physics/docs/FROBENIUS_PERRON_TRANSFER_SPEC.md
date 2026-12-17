# Logistic Map Ulam–von Neumann Invariant Density, Lyapunov $\ln 2$ & Period-3 Collapse Boundary Analysis

## Mathematical Formulation

At full chaos $r = 4$, the quadratic logistic map $f(x) = 4 x (1 - x)$ on $[0, 1]$ is smoothly semiconjugate via $h(\theta) = \sin^2(\pi\theta/2)$ to the symmetric tent map $T(\theta) = 1 - \lvert 2\theta - 1 \rvert$. Pushing Lebesgue measure forward under $h$ yields the exact Frobenius–Perron invariant arcsine density

$$
\rho(x) = \frac{1}{\pi\sqrt{x(1 - x)}}, \qquad \mathbb{E}[x] = \frac{1}{2}, \qquad \mathbb{E}[x^2] = \frac{3}{8}, \qquad \operatorname{Var}(x) = \frac{1}{8},
$$

with exact middle-half probability $\mathbb{P}(x \in [1/4, 3/4]) = 1/3$ and exact Lyapunov exponent $\lambda = \ln 2 = 0.69314718\ldots$

## Failure-Wall Control (Period-3 Stability Window Collapse)

Decreasing the parameter slightly into the Sarkovskii period-3 window ($r = 3.835$) collapses the smooth invariant density into three contracting Dirac spikes: the 3-step return error hits `0.000e0` and the Lyapunov exponent plunges by more than $1.002$ to $\lambda = -0.309647 < 0$, refuting naive assumptions that chaotic ACIMs persist monotonically for all $r > r_\infty$.

## Verification Summary

- **Pure-Rust Oracle (`frobenius_perron_transfer_oracle.rs`):** `max_conj_err = 7.216e-16`, `mean_x = 0.500369`, `m2 = 0.375275`, `lyap = 0.693155` (`err = 8.271e-6`), `mid_prob = 0.333360`; period-3 wall `lyap_p3 = -0.309647`, `p3_return_err = 0.000e0`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
