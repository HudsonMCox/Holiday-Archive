# Wiener's Tauberian Theorem and Non-Vanishing Fourier Spectrum

## 1. Mathematical Overview

**Wiener's Tauberian Theorem (1932)** states that the translates of a kernel $g \in L^1$ span a dense subspace if and only if its Fourier transform $\hat{g}$ vanishes nowhere. On the finite cyclic group $\mathbb{Z}_N$, circulant convolution $C_g$ is invertible precisely when $\hat{g}_k \ne 0$ for all $k \in \lbrace 0, \dots, N-1 \rbrace$.

## 2. Numerical Verification (`wiener_tauberian_conv_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Symmetric Poisson kernel ($r = 0.5$ on $\mathbb{Z}_{32}$) | $\min_k \lvert \hat{g}_k \rvert \ge 1/3$, exact deconvolution $g \ast h = \delta_0$ | `min_spec = 0.333328`, `deconv_err = 2.34e-15`, `span_err = 9.49e-15` | PASS |
| 4-point boxcar kernel on $\mathbb{Z}_{32}$ | Spectral zeros at $k \in \lbrace 8, 16, 24 \rbrace$; Nyquist mode annihilated | `wall_zero_modes = 3`, `wall_annih = 0.000e0`, `wall_proj_err = 1.0000` | PASS |

## 3. Boundary Conditions and Counterexamples

A single vanishing Fourier mode invalidates translation spanning: the 4-point moving average on $\mathbb{Z}_{32}$ has three exact spectral zeros ($k = 8, 16, 24$), placing the unit Nyquist vector $v_j = (-1)^j / \sqrt{32}$ identically in $\ker(C_b)$ with projection error `1.0000`.

## 4. Formal Verification Summary

- **Mathlib4 (`WienerTauberianConvMathlib.lean`):** 9 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`WienerTauberianConvStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
