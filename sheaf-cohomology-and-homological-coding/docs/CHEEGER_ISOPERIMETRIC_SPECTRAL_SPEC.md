# Cheeger-Alon-Milman Spectral Isoperimetric Inequality & Disconnected Cut Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `11` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For a finite connected $d$-regular graph $G = (V, E)$ with normalized Laplacian $L_{\mathrm{norm}} = I - D^{-1/2} A D^{-1/2}$, Fiedler eigenvalue $\lambda_2(G)$, and Cheeger conductance

$$
h(G) = \min_{0 < \mathrm{vol}(S) \le \mathrm{vol}(V)/2} \frac{\lvert \partial S \rvert}{\mathrm{vol}(S)},
$$

the Cheeger-Alon-Milman spectral isoperimetric inequality establishes the exact two-sided sandwich

$$
\frac{\lambda_2(G)}{2} \le h(G) \le \sqrt{2 \lambda_2(G)}.
$$

## Verified Numerical Oracle & Failure-Wall Results

- **Exact Cheeger Saturation on $K_8$ and $Q_3$:**
  - $K_8$: $\lambda_2 = 8/7 \approx 1.142857$, $h = 4/7 \approx 0.571429$ (saturation error `0.00e0`).
  - $Q_3$: $\lambda_2 = 2/3 \approx 0.666667$, $h = 1/3 \approx 0.333333$ (saturation error `5.55e-17`).
- **Interior Sandwich on Cycle $C_{12}$:** $\lambda_2 / 2 = 0.066987 \le h = 1/6 \approx 0.166667 \le \sqrt{2 \lambda_2} = 0.517638$.
- **Failure-Wall Control ($K_4 \sqcup K_4$ Disconnected Graph):** Zero conductance $h = 0$ forces exact collapse of the Fiedler spectral gap $\lambda_2 = 5.55 \times 10^{-17} \to 0$.
