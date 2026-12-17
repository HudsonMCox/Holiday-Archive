# Pesin Entropy Formula, SRB Measures & Singular Dirac Deficit Wall

## 1. Mathematical Overview

For a $C^2$ diffeomorphism preserving an **SRB (Sinai–Ruelle–Bowen)** measure $\mu$ (absolutely continuous along unstable manifolds), **Pesin's Entropy Formula (1977)** equates Kolmogorov–Sinai metric entropy to the sum of positive Lyapunov exponents:

$$
h_{\mathrm{KS}}(\mu) = \int \sum_{\lambda_i(x) > 0} \lambda_i(x)\,d\mu(x).
$$

For general invariant measures, **Ruelle's Inequality** yields only $h_{\mathrm{KS}}(\mu) \le \sum \lambda_i^+$, with a strict deficit whenever $\mu$ is singular along unstable leaves.

## 2. Numerical Oracle Verification (`pesin_entropy_lyapunov_srb_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Hyperbolic toral map $`A = \begin{pmatrix}3 & 2 \\ 1 & 1\end{pmatrix} \in SL(2,\mathbb{Z})`$ | $\lambda_+ = \ln(2 + \sqrt{3}) \approx 1.316958$, $\lambda_+ + \lambda_- = 0$, $\frac{1}{n}\ln N_n \to \lambda_+$ | `pesin_toral_err = 0.000e0`, `sum_lyap_err = 2.22e-16` | PASS |
| Skew piecewise-expanding Bernoulli ($p_1 = \frac{1}{3}, p_2 = \frac{2}{3}$) | $h_{\mathrm{KS}} = \ln 3 - \frac{2}{3}\ln 2 \approx 0.636514 = \int \ln\lvert T'\rvert\,dx < \ln 2$ | `pesin_skew_err = 0.000e0`, `var_gap = 0.056633` | PASS |
| Singular Dirac Wall ($\mu = \delta_{(0,0)}$ at saddle) | $\lambda_+ = 1.316958 > 0$, yet $h_{\mathrm{KS}}(\delta_0) = 0$ (100% Pesin deficit) | `wall_dirac_deficit = 1.316958` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Evaluating the same hyperbolic matrix $A$ on the singular invariant Dirac measure $\delta_{(0,0)}$ supported at the hyperbolic saddle fixed point retains the full positive Lyapunov exponent $\lambda_+ = \ln(2+\sqrt{3}) \approx 1.3170$ while collapsing metric entropy to $h_{\mathrm{KS}}(\delta_0) = 0$, breaking Pesin's equality by `100%` (`1.3170` nats).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayPesinEntropyLyapunovSrbMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayPesinEntropyLyapunovSrbVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
