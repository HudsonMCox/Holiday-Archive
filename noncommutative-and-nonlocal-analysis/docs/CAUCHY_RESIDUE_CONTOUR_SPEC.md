# Cauchy-Goursat Contour Integral, Residue Theorem & Non-Holomorphic / Pole-Jump Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `12` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For a meromorphic function $f$ on a simply connected domain containing a positively oriented simple closed contour $\gamma$, Cauchy's Residue Theorem and the Argument Principle establish

$$
\frac{1}{2\pi i} \oint_{\gamma} f(z)\,dz = \sum_{a_k \in \mathrm{int}(\gamma)} \mathrm{Res}(f, a_k), \qquad \frac{1}{2\pi i} \oint_{\gamma} \frac{p'(z)}{p(z)}\,dz = N_{\mathrm{zeros}}(\gamma).
$$

## Verified Numerical Oracle & Failure-Wall Results

- **Cauchy-Goursat, CIF, Residues & Argument Principle ($\lvert z \rvert = 2, N = 256$):** Holomorphic integral `1.961e-15`, CIF $e^{0.5}$ err `9.072e-16`, residue sum `3` err `1.333e-15`, Argument Principle $N = 3$ err `2.851e-17`.
- **Failure-Wall Controls:**
  - *Pole-boundary jump ($\lvert z \rvert = 1$):* Discontinuous jump from `1.000000` ($a = 0.5$ inside) to `1.255e-16` ($a = 1.5$ outside).
  - *Non-holomorphic wall ($f(z) = \bar{z}$ on $\lvert z \rvert = 2$):* Fails Cauchy-Goursat with exact value $R^2 = 4.000000$ (`err = 0.000e0`).
