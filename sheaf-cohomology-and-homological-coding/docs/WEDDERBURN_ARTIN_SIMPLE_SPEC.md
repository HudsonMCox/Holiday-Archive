# Wedderburn–Artin Semisimple Ring Decomposition and Jacobson Radical Boundary

## 1. Mathematical Overview

The **Wedderburn–Artin Theorem** proves that every semisimple Artinian ring decomposes uniquely as a finite direct product of simple matrix rings over division rings; for a finite group algebra $\mathbb{C}[G]$ in characteristic $0$, Maschke's theorem guarantees semisimplicity and yields $\mathbb{C}[G] \cong \bigoplus_{i=1}^r M_{d_i}(\mathbb{C})$ with $\sum_{i=1}^r d_i^2 = \lvert G \rvert$, spanned by mutually orthogonal central idempotents $\sum_{i=1}^r e_i = 1$.

## 2. Numerical Verification (`wedderburn_artin_simple_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Group algebra $\mathbb{R}[S_3] \cong \mathbb{R} \oplus \mathbb{R} \oplus M_2(\mathbb{R})$ | $e_i^2 = e_i$, $e_i e_j = 0$, $\sum e_i = I_6$, $e_i g = g e_i$, $\operatorname{tr}(e_i) = (1, 1, 4)$ | `idem_err = 1.11e-16`, `orth_err = 0.000e0`, `part_err = 0.000e0`, `cent_err = 0.000e0`, `traces = [1, 1, 4]` | PASS |
| Group degree sums ($S_3, S_4, A_5$) | $1^2+1^2+2^2=6$, $1^2+1^2+2^2+3^2+3^2=24$, $1^2+3^2+3^2+4^2+5^2=60$ | Verified exactly | PASS |
| Dual-number algebra $\mathbb{R}[\varepsilon]/(\varepsilon^2)$ | Non-zero Jacobson radical $J = (\varepsilon)$ with $\lVert \varepsilon \rVert_F = 1$ and $\varepsilon^2 = 0$ | `rad_norm = 1.0000`, `rad_sq = 0.000e0` | PASS |

## 3. Boundary Conditions and Counterexamples

Semisimplicity is strictly necessary for a direct product of matrix rings: the 2-dimensional commutative Artinian algebra $\mathbb{R}[\varepsilon]/(\varepsilon^2)$ (represented by $2 \times 2$ upper-triangular Toeplitz matrices) contains the non-trivial nilpotent Jacobson radical $J = \mathbb{R}\varepsilon$ ($\varepsilon \neq 0$, $\varepsilon^2 = 0$), which admits no complementary ideal.

## 4. Formal Verification Summary

- **Mathlib4 (`WedderburnArtinSimpleMathlib.lean`):** 11 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`WedderburnArtinSimpleStandalone.lean`):** 11 machine-checked theorems (including verified SOS Gram certificates).
