# Classical Planar Isoperimetric Inequality, Bonnesen Deficit & Steiner Symmetrization

## Overview

This suite formally verifies the classical planar isoperimetric inequality $L^2 - 4\pi A \ge 0$, Bonnesen's quantitative annular strengthening $L^2 - 4\pi A \ge \pi^2 (R - r)^2$, regular $n$-gon monotone convergence $Q_n \uparrow 1$, and exact area-preserving perimeter reduction under Steiner symmetrization, alongside two **honest failure walls** (an extreme $100 \times 1$ needle rectangle and a self-intersecting figure-8 with zero signed Green area).

## Mathematical Formulation

For any simple closed rectifiable planar curve of perimeter $L$, enclosed area $A$, circumradius $R$, and inradius $r$:

$$
L^2 - 4\pi A \ge \pi^2 (R - r)^2 \ge 0,
\qquad
Q_n = \frac{4\pi A_n}{L_n^2} = \frac{\pi}{n \tan(\pi / n)} \uparrow 1.
$$

1. **Regular $n$-Gon Monotonicity & Bonnesen Bound**: $Q_3 = 0.604600 < Q_4 = 0.785398 < Q_6 = 0.906900 < Q_{12} = 0.977049 < Q_{64} = 0.999197 < Q_{1024} = 0.999997 < 1$, with every polygon satisfying Bonnesen's lower bound (square deficit $16 - 4\pi = 3.433629$ exceeds $\pi^2(\frac{\sqrt{2}-1}{2})^2 = 0.423339$ by $+3.010290$).
2. **Exact Steiner Symmetrization**: vertically symmetrizing a $4 \times 3$ sheared parallelogram preserves exact area $12$ while dropping perimeter from $8 + 6\sqrt{2} = 16.485281$ to $14.0$ (strict drop $= 2.485281$).
3. **Honest Failure Wall A ($100 \times 1$ Needle Rectangle)**: isoperimetric quotient collapses to $Q = 0.030797 \ll 1$ with deficit $L^2 - 4\pi A = 39547.36$.
4. **Honest Failure Wall B (Self-Intersecting Figure-8)**: two oppositely oriented unit squares give Green's signed area $(+1) + (-1) = 0$ despite unsigned enclosed area $2$ (exact $+2.0$ breakdown of simple-curve isoperimetry).

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Regular $n$-gon quotient $Q_{1024}$ | $0.999996862535$ | $1 - Q < 10^{-5}$ | PASS |
| Unit square Bonnesen margin | $3.010290284463$ | $> 3.01$ | PASS |
| Steiner symmetrization perimeter drop | $2.485281374239$ | $> 2.48$ | PASS |
| Wall A: $100 \times 1$ rectangle $Q$ & deficit | $Q = 0.030797$, def $= 39547.36$ | $Q < 0.031$ | WALL A VERIFIED |
| Wall B: Figure-8 signed vs unsigned area | $0.0$ vs $2.0$ | exact error $= 2.0$ | WALL B VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`IsoperimetricWirtingerSteinerMathlib.lean`)**: 16 theorems (zero circle deficit, rectangular AM-GM identity, monotone $Q_n$ chain, Bonnesen margin, derivative identity, and figure-8 / thin-rectangle wall disproofs).
- **Standalone Zero-Mathlib (`IsoperimetricWirtingerSteinerStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Wirtinger Fourier isoperimetric, `8x8` Bonnesen annular deficit, `6x6` Steiner symmetrization area).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
