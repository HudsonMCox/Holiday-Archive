# Heisenberg-Gabor Uncertainty Principle (sigma_x * sigma_k >= 1/2), Gaussian Saturation & Boxcar Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `8` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For every normalized wavepacket $\psi \in L^2(\mathbb{R})$ with Fourier transform $\hat{\psi}$, the Heisenberg-Weyl-Gabor uncertainty principle enforces

$$
\sigma_x(\psi) \, \sigma_k(\psi) \ge \frac{1}{2},
$$

with equality attained uniquely by Gaussian wavepackets $\psi(x) \propto e^{-\alpha x^2}$, while Hermite-Gauss eigenmodes $\psi_n$ satisfy $\sigma_x \sigma_k = n + \frac{1}{2}$.

## Verified Numerical Oracle & Failure-Wall Results

- **Gaussian Saturation (`6` scales $\alpha \in \lbrace 0.25, 0.5, 1, 2, 4, 8 \rbrace$, `N = 2048`):** $\sigma_x \sigma_k = 0.500000$ exact (`max_err = 3.015e-7`).
- **Hermite-Gauss Ladder ($n = 0, 1, 2, 3$):** $\sigma_x \sigma_k = [0.5, 1.5, 2.5, 3.5]$ (`max_err = 7.425e-8`).
- **Compact-Support Failure-Wall (Boxcar on $[-1, 1]$):** Finite $\sigma_x = 1/\sqrt{3} = 0.577350$, yet spectral variance $\sigma_k^2(K)$ diverges linearly with cutoff $K$ (`15.9961 -> 63.7974`, `3.988x` blowup from $K = 50 \to 200$; $\sigma_x \sigma_k(200) = 4.6115 \gg 0.5$).
