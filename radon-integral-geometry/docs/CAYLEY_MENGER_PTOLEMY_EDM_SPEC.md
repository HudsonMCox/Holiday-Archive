# Cayley-Menger Determinant, Ptolemy Cyclic Inequality & Non-Euclidean Wall

## Overview

This suite formally verifies exact Cayley-Menger determinant Euclidean distance geometry ($16 A^2 = -\det \mathrm{CM}_3$ on the 3-4-5 right triangle $= 576$ and side-2 equilateral triangle $= 48$) and Ptolemy's inequality ($AC \cdot BD \le AB \cdot CD + BC \cdot DA$, exact equality on cyclic $3 \times 4$ rectangle vs strict squared gap $+36$ on a non-cyclic kite), contrasted with the **non-Euclidean triangle-violation wall** on distances $(1, 1, 3)$ where $-\det \mathrm{CM}_3 = -45 < 0$ certifies impossibility of any Euclidean embedding.

## Mathematical Formulation

$$
-\det \begin{pmatrix} 0 & 1 & 1 & 1 \\ 1 & 0 & a^2 & b^2 \\ 1 & a^2 & 0 & c^2 \\ 1 & b^2 & c^2 & 0 \end{pmatrix}
= (a + b + c)(-a + b + c)(a - b + c)(a + b - c) = 16 A^2.
$$

## Pure-Rust (`-O`) Exact Integer Oracle Summary

| Metric | Exact `i64` Value | Expected | Status |
| :--- | :--- | :--- | :--- |
| 3-4-5 right triangle $-\det \mathrm{CM}_3$ | $576$ ($16 \cdot 6^2$) | exact $576$ | PASS |
| Side-2 equilateral $-\det \mathrm{CM}_3$ | $48$ | exact $48$ | PASS |
| Ptolemy cyclic $3 \times 4$ vs non-cyclic kite | diff $= 0$ / gap $= +36$ | sharp cyclic equality | PASS |
| Wall: $(1, 1, 3)$ non-Euclidean $-\det \mathrm{CM}_3$ | $-45 < 0$ | no Euclidean embedding | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`CayleyMengerPtolemyEdmMathlib.lean`)**: 16 theorems (general Heron-Cayley-Menger algebraic identity, right-triangle reduction, Ptolemy equality & strict kite gap, derivative identity, and non-Euclidean disproofs).
- **Standalone Zero-Mathlib (`CayleyMengerPtolemyEdmStandalone.lean`)**: 18 theorems (15 core exact integer theorems + 3 live Holiday SOS certificates: `10x10` Cayley-Menger EDM Gram, `8x8` Ptolemy cyclic inversion, `6x6` Heron simplex volume).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
