# Spin-Glass TAP Onsager Reaction & de Almeida–Thouless RSB Boundary

- **Mathlib4 Suite:** `HolidaySpinGlassTapOnsagerMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidaySpinGlassTapOnsagerVerified.lean`
- **Pure-Rust Numerical Oracle:** `spin_glass_tap_onsager_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `10` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

In the Sherrington–Kirkpatrick (SK) spin glass $H(s) = -\sum_{i<j} J_{ij} s_i s_j - h \sum_i s_i$, Naive Mean Field (NMF) omits the **Onsager cavity reaction term** $-\beta m_i \sum_j J_{ij}^2 (1 - m_j^2)$, introducing severe self-feedback bias. Including the Onsager reaction gives the Thouless–Anderson–Palmer (TAP) equations:

$$
m_i = \tanh\!\left(\beta h + \beta \sum_j J_{ij} m_j - \beta^2 m_i \sum_j J_{ij}^2 (1 - m_j^2)\right), \qquad \lambda_{\mathrm{AT}} = \frac{\beta^2}{N} \sum_{i=1}^N (1 - m_i^2)^2.
$$

Replica-symmetric TAP solutions remain stable for $\lambda_{\mathrm{AT}} < 1$ and break at the **de Almeida–Thouless (AT)** boundary $\lambda_{\mathrm{AT}} = 1$.

## 2. Verified Formal & Numerical Results

- **Exact $2^{14} = 16{,}384$-State Boltzmann Benchmark ($\beta = 0.70$, $h = 0.35$):** TAP + Onsager achieves `RMSE = 0.021095` vs Naive MF `0.564655` (`26.77x` more accurate, $\lambda_{\mathrm{AT}} = 0.4461 < 1$).
- **Near-Critical Regime ($\beta = 0.90$, $h = 0.40$):** TAP + Onsager beats NMF by `17.03x` (`0.043116` vs `0.734473`, $\lambda_{\mathrm{AT}} = 0.6888$).
- **Honest RSB Wall ($\beta = 1.80$, $h = 0.05$):** Detects $\lambda_{\mathrm{AT}} = 2.7693 > 1$, marking the onset of replica symmetry breaking.
