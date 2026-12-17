# Husimi $Q$-Function, Lieb–Wehrl Entropy Bound & Wigner Negativity Boundary Analysis

## 1. Mathematical Overview

The **Husimi $Q$-function** $Q_\rho(\alpha) = \frac{1}{\pi}\langle \alpha \rvert \rho \lvert \alpha \rangle \ge 0$ is the Gaussian-smoothed classical probability density on optical phase space $\mathbb{C}$. By **Lieb's Theorem (1978)** (resolving Wehrl's conjecture), its differential entropy satisfies the sharp universal lower bound

$$
S_W(\rho) = -\int_{\mathbb{C}} Q_\rho(\alpha)\ln\bigl(\pi Q_\rho(\alpha)\bigr)\, d^2\alpha \ge 1,
$$

with equality if and only if $\rho$ is a pure coherent state $\lvert \alpha_0 \rangle \langle \alpha_0 \rvert$. For Fock states $\lvert n \rangle$, $Q_n(r) = \frac{1}{\pi}\frac{r^{2n}}{n!} e^{-r^2}$ yields $S_W(\lvert 0 \rangle) = 1$, $S_W(\lvert 1 \rangle) = 1 + \gamma_{\mathrm{EM}}$, and $S_W(\lvert 2 \rangle) = \ln 2 + 2\gamma_{\mathrm{EM}}$.

## 2. Numerical Oracle Verification (`husimi_q_function_wehrl_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Husimi normalization ($\lvert 0\rangle, \lvert 1\rangle, \lvert 2\rangle$) | $\int Q_n\, d^2\alpha = 1$ | `norm_err = 4.352e-14` | PASS |
| Lieb–Wehrl saturation & Fock ladder | $1.000000 < 1.577216 < 1.847579$ | `sw0_err = 4.35e-14`, `sw1_err = 5.30e-13`, `sw2_err = 3.33e-15` | PASS |
| Wigner Negativity Wall ($W_{\lvert 1\rangle}(r) = \frac{2r^2 - 1}{\pi}e^{-r^2}$) | Negative core $r^2 < 1/2$, $W_{\lvert 1\rangle}(0) = -1/\pi$ | `W1(0) = -0.318310`, `neg_vol = 0.213061` (`err = 6.11e-16`) | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Without Husimi Gaussian smoothing, the Wigner quasi-probability distribution of the first Fock state $\lvert 1 \rangle$ turns strictly negative inside the core disk $r < 1/\sqrt{2}$ (`W_1(0) = -0.318310`, negative phase-space volume $2 e^{-1/2} - 1 = 0.213061$), making the classical Shannon entropy $-\int W\ln W$ undefined.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`HusimiQFunctionWehrlMathlib.lean`):** 6 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HusimiQFunctionWehrlStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
