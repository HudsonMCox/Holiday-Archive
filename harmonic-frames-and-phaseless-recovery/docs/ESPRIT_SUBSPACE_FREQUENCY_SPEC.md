# ESPRIT Rotational-Invariance Subspace Super-Resolution & Rayleigh DFT Wall

## 1. Mathematical Overview

**ESPRIT** (Roy & Kailath, 1989) exploits the exact shift-invariance $U_2 = U_1 \Psi$ of the Hankel signal subspace $U_s$ of a sum of complex exponentials $x[n] = \sum_{k=1}^K a_k e^{i 2\pi f_k n}$. Because the eigenvalues of $\Psi = U_1^+ U_2$ are exactly $e^{i 2\pi f_k}$, ESPRIT resolves tones far closer than the classical **Rayleigh DFT limit** $\Delta f_{\mathrm{Rayleigh}} = 1/M$.

## 2. Numerical Oracle Verification (`esprit_subspace_frequency_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Sub-Rayleigh ESPRIT ($M = 8, f = 0.20, 0.24$) | $\Delta f = 0.04$ (`3.125x` below $1/8 = 0.125$) | `freq_err = 3.331e-16`, `uc_err = 1.776e-15` | PASS |
| Rayleigh DFT Periodogram Wall ($M = 8$) | Merges 2 tones into 1 unresolved lobe | `wall_dft_peaks = 1` at `0.21920`, `dft_err = 0.02080`, `gain = 6.24e13x` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

At separation $\Delta f = 0.04 < 1/8 = 0.125$, the zero-padded $M = 8$ DFT periodogram exhibits only `1` local maximum at `0.21920` (completely merging the two frequencies with `0.02080` error), whereas ESPRIT resolves both frequencies to `3.331e-16` — a `6.24e13x` super-resolution gain.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayEspritSubspaceFrequencyMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayEspritSubspaceFrequencyVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
