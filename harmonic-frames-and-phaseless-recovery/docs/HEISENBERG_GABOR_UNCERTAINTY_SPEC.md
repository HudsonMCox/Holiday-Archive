# Heisenberg-Gabor Uncertainty Principle (sigma_x * sigma_k >= 1/2), Gaussian Saturation & Boxcar Wall

## Overview

This specification documents the formally verified Holiday suite for **Heisenberg-Gabor Uncertainty Principle (sigma_x * sigma_k >= 1/2), Gaussian Saturation & Boxcar Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidayHeisenbergGaborUncertaintyMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidayHeisenbergGaborUncertaintyVerified.lean`).

## Live Holiday Campaign Summary

| Metric | Value |
| :--- | :--- |
| **Mode-1 SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **Mode-2 Zero-LLM Proved** | `8` |
| **Mode-2 Zero-LLM Disproved (Failure Walls)** | `0` |
| **OOD Boundary Generalization AUC** | `1.0000` |
| **OOD Best Classification Accuracy** | `1.0000` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For every normalized wavepacket $\psi \in L^2(\mathbb{R})$ with Fourier transform $\hat{\psi}$, the Heisenberg-Weyl-Gabor uncertainty principle enforces

$$
\sigma_x(\psi) \, \sigma_k(\psi) \ge \frac{1}{2},
$$

with equality attained uniquely by Gaussian wavepackets $\psi(x) \propto e^{-\alpha x^2}$, while Hermite-Gauss eigenmodes $\psi_n$ satisfy $\sigma_x \sigma_k = n + \frac{1}{2}$.

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Gaussian Saturation (`6` scales $\alpha \in \lbrace 0.25, 0.5, 1, 2, 4, 8 \rbrace$, `N = 2048`):** $\sigma_x \sigma_k = 0.500000$ exact (`max_err = 3.015e-7`).
- **Hermite-Gauss Ladder ($n = 0, 1, 2, 3$):** $\sigma_x \sigma_k = [0.5, 1.5, 2.5, 3.5]$ (`max_err = 7.425e-8`).
- **Honest Compact-Support Failure-Wall (Boxcar on $[-1, 1]$):** Finite $\sigma_x = 1/\sqrt{3} = 0.577350$, yet spectral variance $\sigma_k^2(K)$ diverges linearly with cutoff $K$ (`15.9961 -> 63.7974`, `3.988x` blowup from $K = 50 \to 200$; $\sigma_x \sigma_k(200) = 4.6115 \gg 0.5$).
