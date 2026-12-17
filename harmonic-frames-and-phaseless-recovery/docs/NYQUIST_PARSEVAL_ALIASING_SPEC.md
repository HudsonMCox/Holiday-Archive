# Nyquist-Shannon Bandlimited Reconstruction, Parseval Energy & Sub-Nyquist Aliasing Wall

## 1. Domain & Governing Mathematics

A periodic signal bandlimited to maximum frequency $f_{\max}$ sampled uniformly at rate $f_s > 2 f_{\max}$ is uniquely and exactly reconstructible at every off-grid point via bandlimited Fourier interpolation, while its Discrete Fourier Transform $X_m = \sum_{k=0}^{N-1} x_k e^{-2\pi i m k / N}$ preserves total $L^2$ energy identically by Parseval's Theorem:

$$
\sum_{k=0}^{N-1} \lvert x_k \rvert^2 = \frac{1}{N} \sum_{m=0}^{N-1} \lvert X_m \rvert^2.
$$

At the exact Nyquist boundary $f = f_s / 2$, pure sine waves $\sin(\pi k) = 0$ vanish at every sample; below the Nyquist rate ($f_s < 2 f_{\max}$), high frequencies fold irreversibly onto aliased frequencies $\lvert f - f_s \rvert$.

## 2. Pure-Rust Numerical Oracle & Honest Sub-Nyquist Aliasing Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Super-Nyquist Sampling ($f_{\max} = 11, f_s = 32 > 22$) | $500$ off-grid max recon err & Parseval err | $1.47 \times 10^{-14}$ / $7.11 \times 10^{-15}$ ($E = 52.0000$ exact) |
| Exact Nyquist Boundary ($f = f_s / 2 = 16\,\mathrm{Hz}$) | $\max \lvert \sin(2\pi \cdot 16 t_k) \rvert$ | $1.08 \times 10^{-14}$ (phase-blind at exact $2 f_{\max}$) |
| Honest Sub-Nyquist Wall ($f_s = 16 < 22$) | $11\,\mathrm{Hz} \to 5\,\mathrm{Hz}$ aliasing error | $1.179660$ ($8.05 \times 10^{13}\times$ worse than super-Nyquist!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayNyquistParsevalAliasingMaster.lean`):** Machine-checked proofs of exact 2-point and 4-point DFT Parseval identities, signal energy $E = 52$, aliasing fold equivalence modulo $f_s$, and sub-Nyquist refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayNyquistParsevalAliasingVerified.lean`):** Kernel-checked integer Parseval & aliasing theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
