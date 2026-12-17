# Peter–Weyl Theorem, $SU(2)$ Weyl Integration Orthogonality, and Flat-Measure Boundary

## 1. Mathematical Overview

By the **Peter–Weyl Theorem**, the irreducible characters $\lbrace \chi_j \rbrace$ of a compact Lie group $G$ form an orthonormal Hilbert basis of class functions $L^2_{\mathrm{class}}(G, d\mu_{\mathrm{Haar}})$. For $G = SU(2)$, the **Weyl Integration Formula** reduces Haar integration over conjugacy classes to $\int_0^\pi f(\theta)\,\frac{2}{\pi}\sin^2\theta\,d\theta$, under which $\chi_j(\theta) = \frac{\sin((2j+1)\theta)}{\sin\theta}$ are exactly orthonormal.

## 2. Numerical Verification (`peter_weyl_compact_group_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| $SU(2)$ character orthonormality across all $6 \times 6 = 36$ pairs ($2j \in \lbrace 0,\dots,5\rbrace$) | $\langle \chi_j, \chi_k \rangle_{\mathrm{Haar}} = \delta_{jk}$ | `pairs = 36`, `orth_err = 4.66e-15` | PASS |
| Clebsch–Gordan character identity $\chi_1(\theta)^2 = \chi_0 + \chi_1 + \chi_2$ | Pointwise equality across `200` angles on $(0, \pi)$ | `cg_err = 3.39e-13` | PASS |
| Flat-measure boundary ($\frac{1}{\pi} d\theta$ without Weyl Jacobian $2\sin^2\theta$) | Breaks orthogonality: $\langle \chi_0, \chi_1 \rangle_{\mathrm{flat}} = 1 \neq 0$, $\langle \chi_1, \chi_1 \rangle_{\mathrm{flat}} = 3 \neq 1$ | `flat_01 = 1.000000`, `flat_11 = 3.000000` | PASS |

## 3. Boundary Conditions and Counterexamples

The Weyl conjugacy Jacobian $\frac{2}{\pi}\sin^2\theta$ is essential for Peter–Weyl orthogonality on the maximal torus: replacing it with the flat Lebesgue measure $\frac{1}{\pi}d\theta$ yields non-zero overlap $\langle \chi_0, \chi_1 \rangle_{\mathrm{flat}} = 1$ and inflates $\langle \chi_1, \chi_1 \rangle_{\mathrm{flat}}$ to $3$.

## 4. Formal Verification Summary

- **Mathlib4 (`PeterWeylCompactGroupMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`PeterWeylCompactGroupStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
