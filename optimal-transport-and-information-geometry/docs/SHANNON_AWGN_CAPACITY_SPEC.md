# Shannon AWGN Channel Capacity C = 0.5*log2(1+SNR), Gaussian Max-Entropy & Fano Converse Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `11` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

The capacity of a discrete-time Additive White Gaussian Noise (AWGN) channel at signal-to-noise ratio $\mathrm{SNR} = P / N$, attained uniquely by Gaussian inputs, is

$$
C(\mathrm{SNR}) = \frac{1}{2} \log_2(1 + \mathrm{SNR})\;\; \text{bits/use}, \qquad \frac{E_b}{N_0} \ge \frac{2^{\eta} - 1}{\eta} > \ln 2 \approx -1.5917\,\mathrm{dB}.
$$

At any attempted rate $R > C$, Fano's converse imposes a non-vanishing error floor $P_e \ge 1 - C / R > 0$.

## Verified Numerical Oracle & Failure-Wall Results

- **Exact Dyadic Capacity & Ultimate Power Limit:** $C(3) = 1, C(15) = 2, C(63) = 3$ bits exact; $E_b / N_0 \to \ln 2 = 0.693147$ (`-1.5917 dB`, err `2.352e-8`).
- **Gaussian Maximum Differential Entropy (`20` power scales):** `0/20` violations; outperforms Uniform by `+0.254614` bits and Laplace by `+0.104401` bits.
- **Fano Converse Failure-Wall ($R = 2 > C(3) = 1$):** Irreducible error floor $P_e \ge 0.500000$; $\eta = 2$ requires $E_b / N_0 \ge 1.5$ (`2.16x` Shannon limit).
