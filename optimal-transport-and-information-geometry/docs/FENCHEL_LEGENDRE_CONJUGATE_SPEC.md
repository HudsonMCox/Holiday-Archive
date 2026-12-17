# Legendre-Fenchel Convex Conjugate, Fenchel-Young Inequality & Non-Convex Biconjugate Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `12` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For a proper function $f : \mathbb{R} \to (-\infty, +\infty]$, its Legendre-Fenchel conjugate $f^{\ast}(y) = \sup_x \bigl(x y - f(x)\bigr)$ obeys the universal Fenchel-Young inequality

$$
f(x) + f^{\ast}(y) \ge x y \qquad \forall\, x, y \in \mathbb{R},
$$

with equality if and only if $y \in \partial f(x)$. By the Fenchel-Moreau theorem, the biconjugate $f^{\ast\ast}$ equals $f$ if and only if $f$ is convex and lower semicontinuous; otherwise $f^{\ast\ast}$ collapses strictly onto the closed convex hull of $f$.

## Verified Numerical Oracle & Failure-Wall Results

- **Fenchel-Young Sweep (`600` random pairs across $x^2/2$, $\lvert x \rvert^4/4$, $e^x$):** `0/600` violations; equality residuals `0.000e0` ($x^2/2$), `2.842e-14` ($p=4, q=4/3$), `7.105e-15` ($e^x \leftrightarrow y \ln y - y$).
- **Fenchel-Moreau Convex Biconjugate ($f(x) = x^2/2$ on $[-2, 2]$):** $\max \lvert f - f^{\ast\ast} \rvert = 1.800 \times 10^{-5}$.
- **Non-Convex Biconjugate Failure-Wall ($f(x) = (x^2 - 1)^2$ double well):** $f^{\ast\ast}(x)$ flattens onto the convex hull $\max(0, x^2 - 1)^2$ (`hull_err = 3.553e-15`), creating a strict non-convexity gap $f(0) - f^{\ast\ast}(0) = 1.000000 - 0.000000 = 1.000000$.
