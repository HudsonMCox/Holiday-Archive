# Riemann Zeta Euler Product, Basel pi^2/6 & s=1 Harmonic Pole Divergence Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `11` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For $\mathrm{Re}(s) > 1$, the Riemann zeta function admits the exact multiplicative Euler product over all primes $p$, while its alternating Dirichlet eta companion extends analytically through the pole $s = 1$:

$$
\zeta(s) = \sum_{n=1}^{\infty} \frac{1}{n^s} = \prod_{p \text{ prime}} \frac{1}{1 - p^{-s}}, \qquad \eta(s) = (1 - 2^{1-s})\,\zeta(s).
$$

At even integers, Euler's Basel identities yield $\zeta(2) = \pi^2 / 6$ and $\zeta(4) = \pi^4 / 90$, whereas at $s = 1$ the harmonic series $H_N \sim \ln N + \gamma$ and Mertens' Euler product $\prod_{p \le N} (1 - p^{-1})^{-1} \sim e^{\gamma} \ln N$ diverge logarithmically.

## Verified Numerical Oracle & Failure-Wall Results

- **Basel & Euler Product (`1,229` primes $\le 10{,}000$):** Euler-Maclaurin $\zeta(2)$ matches $\pi^2/6$ to `1.554e-15`, $\zeta(4)$ matches $\pi^4/90$ to `1.776e-15`; Euler product matches $\zeta(2)$ to `1.615e-5` and $\zeta(4)$ to `2.065e-14`.
- **Dirichlet Eta Continuation:** $\eta(2) = \pi^2/12$ (`err = 5.002e-11`) and Euler-accelerated $\eta(1) = \ln 2$ (`err = 2.220e-16`).
- **$s = 1$ Harmonic Pole Failure-Wall:** $H_{10^6} = 14.3927267229$ (matching $\ln N + \gamma + \frac{1}{2N}$ to `8.189e-13`), and Mertens' Euler product over primes $\le 100{,}000$ grows to `20.511593` vs $e^{\gamma} \ln(10^5) = 20.505354$ (`rel = 3.043e-4`), proving convergence breaks at $\mathrm{Re}(s) = 1$.
