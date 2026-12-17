# Radon Fourier Projection-Slice Theorem, Helgason Mass & Missing-Wedge Limited-Angle Wall

## Overview

This specification documents the formally verified Holiday suite for **Radon Fourier Projection-Slice Theorem, Helgason Mass & Missing-Wedge Limited-Angle Wall**, combining a Pure-Rust (`-O`, zero external crates) numerical oracle with honest failure-wall controls, live Holiday engine SOS & Mode-2 zero-LLM formal proofs (`tokens_seen_by_core == 0`), a Mathlib4 Master suite (`HolidayRadonProjectionSliceMaster.lean`), and a Standalone Zero-Mathlib Lean 4 suite (`HolidayRadonProjectionSliceVerified.lean`).

## Live Holiday Campaign Summary

| Metric | Value |
| :--- | :--- |
| **Mode-1 SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **Mode-2 Zero-LLM Proved** | `12` |
| **Mode-2 Zero-LLM Disproved (Failure Walls)** | `0` |
| **OOD Boundary Generalization AUC** | `1.0000` |
| **OOD Best Classification Accuracy** | `1.0000` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

The Fourier Projection-Slice Theorem identifies the 1D Fourier transform of the Radon projection $R_{\theta} f$ at angle $\theta$ with the radial slice of the 2D Fourier transform $\hat{f}$:

$$
\mathcal{F}_1 \bigl[ R_{\theta} f \bigr](\omega) = \mathcal{F}_2 [f](\omega \cos\theta, \omega \sin\theta), \qquad \int_{-\infty}^{\infty} R_{\theta} f(s)\,ds = \iint_{\mathbb{R}^2} f(x, y)\,dx\,dy.
$$

Consequently, restricting tomographic views to $\lvert \theta \rvert \le 60^{\circ}$ leaves a $60^{\circ}$ missing wedge ($1/3$ of 2D Fourier space) unobserved, creating invisible ghost modes.

## Verified Numerical Oracle & Honest Failure-Wall Results

- **Fourier Projection-Slice (`16` angles $\times$ `8` frequencies = `128` checks):** `max_slice_err = 5.329e-15`, Helgason mass conservation err `6.217e-15`.
- **Honest $60^{\circ}$ Missing-Wedge Failure-Wall (`33.33%` blind spot):** Ghost wavepacket localized at $k = (0, 6)$ inside the missing wedge has only `2.030e-9` captured energy (`99.999999%` invisible to limited-angle Radon!).
