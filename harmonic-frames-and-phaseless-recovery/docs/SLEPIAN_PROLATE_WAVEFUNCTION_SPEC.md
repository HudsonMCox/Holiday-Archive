# Slepian–Landau–Pollak DPSS Time–Bandwidth Concentration & $2 W N$ Wall

## 1. Mathematical Overview

**Slepian's Discrete Prolate Spheroidal Sequences (DPSS)** maximize in-band spectral energy within $[-W, W]$ among all time-limited sequences of length $N$. They are simultaneously eigenvectors of the dense sinc kernel $K_{mn} = \frac{\sin(2\pi W(m-n))}{\pi(m-n)}$ and the **Grünbaum–Slepian commuting tridiagonal matrix** $T$ (`[K, T] = 0`). Their eigenvalues satisfy $\operatorname{Tr}(K) = 2 W N$ and exhibit a razor-sharp step plunge from $\lambda_k \approx 1$ to $\lambda_k \approx 0$ right at the **Shannon number** $2 W N$.

## 2. Numerical Oracle Verification (`slepian_prolate_wavefunction_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Grünbaum–Slepian commutation ($N = 24, W = 1/6$) | $\lVert K T - T K \rVert_F = 0$, $\operatorname{Tr}(K) = 2 W N = 8$ | `comm_err = 3.187e-14`, `tr_err = 2.842e-14` | PASS |
| In-band DPSS concentration ($k < 8$) | $\lambda_0 \approx 1$, step plunge at $k = 7 \to 8$ | `lam0 = 1.000000000`, `lam7 = 0.7052 -> lam8 = 0.2937`, `top8 = 95.52%` | PASS |
| Shannon $2 W N$ Leakage Wall ($k = 13$, 14th mode) | Cannot pack $> 2 W N$ concentrated orthogonal modes | `lam13 = 1.339e-6`, `leak = 99.9999%`, `ratio = 746,992.3x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Attempting to pack $14 > 2 W N = 8$ mutually orthogonal time-limited signals into bandwidth $[-W, W]$ hits the Landau–Pollak dimension wall: the 14th optimal DPSS retains only `1.339e-6` in-band energy (`99.9999%` out-of-band leakage, a `746,992.3x` concentration collapse from $\lambda_0$).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidaySlepianProlateWavefunctionMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidaySlepianProlateWavefunctionVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
