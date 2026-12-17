# Marchenko–Pastur Free-Probability Spectral Law & BBP Rank-1 Spike Escape Wall

## 1. Domain & Frontier Problem
For high-dimensional sample covariance matrices $S = \frac{1}{n} X X^\top$ with aspect ratio $\gamma = p / n \in (0, 1)$, the limiting empirical spectral distribution converges to the Marchenko–Pastur law supported on $[\lambda_-, \lambda_+] = [(1 - \sqrt{\gamma})^2, (1 + \sqrt{\gamma})^2]$ with exact Narayana free-probability moments $m_1 = 1$, $m_2 = 1 + \gamma$, $m_3 = 1 + 3\gamma + \gamma^2$, $m_4 = 1 + 6\gamma + 6\gamma^2 + \gamma^3$. Under a rank-1 population spike $\theta$, the Baik–Ben Arous–Péché (BBP) phase transition occurs sharply at $\theta_c = \sqrt{\gamma}$: sub-threshold spikes $\theta \le \sqrt{\gamma}$ remain undetectable inside the bulk, while supercritical spikes $\theta > \sqrt{\gamma}$ detach to

$$
\lambda_{\mathrm{BBP}}(\theta) = (1 + \theta)\left(1 + \frac{\gamma}{\theta}\right) > \lambda_+ = (1 + \sqrt{\gamma})^2.
$$

## 2. Exact Pure-Rust Numerical Oracle (`marchenko_pastur_rmt_oracle.rs`)
At $\gamma = 1/4$ ($\lambda_- = 0.25, \lambda_+ = 2.25, \theta_c = 0.5$):
- **Free-Probability Moments:** Trigonometric quadrature recovers $m_0, m_1, m_2 = 1.25, m_3 = 1.8125, m_4 = 2.890625$ to `max_err = 1.776e-15`.
- **BBP Critical Attachment:** $\lambda_{\mathrm{BBP}}(0.5) = 2.25 = \lambda_+$ (`err = 0.000e0`).
- **Honest Failure Wall (BBP Spike Bulk Escape at $\theta = 3.0 > 0.5$):** Top eigenvalue escapes to exact $\lambda_{\mathrm{BBP}} = 13/3 = 4.333333$ (`err = 0.000e0`), an escape gap of $25/12 = 2.083333$ above the MP bulk edge, with exact squared eigenvector overlap $35/39 = 0.897436$ (`err = 0.000e0`).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayMarchenkoPasturRandomMatrixMaster.lean`):** 16 machine-checked theorems including the general algebraic proof that $\lambda_{\mathrm{BBP}}(\theta) - \lambda_+ = (\theta - \sqrt{\gamma})^2 / \theta > 0$ for all $\theta > \sqrt{\gamma}$ (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayMarchenkoPasturRandomMatrixVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
