# Elliptic Curve Chord-and-Tangent Group Law on $E(\mathbb{F}_{11})$ and Nodal Cubic Boundary

## 1. Mathematical Overview

A nonsingular Weierstrass cubic $E : y^2 = x^3 + ax + b$ ($\Delta = -16(4a^3 + 27b^2) \neq 0$) together with the point at infinity $\mathcal{O}$ forms an abelian group under the **chord-and-tangent addition law**, with point count over $\mathbb{F}_p$ bounded by Hasse's inequality $\lvert \#E(\mathbb{F}_p) - (p + 1) \rvert \le 2\sqrt{p}$.

## 2. Numerical Verification (`elliptic_group_law_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Nonsingular $E(\mathbb{F}_{11}) : y^2 = x^3 - x + 1$ | $4a^3 + 27b^2 = 23 \equiv 1 \pmod{11}$, $\#E(\mathbb{F}_{11}) = 10$, Frobenius trace $a_{11} = 2$ | `order = 10`, `ap = 2`, `disc_core = 23` | PASS |
| Exhaustive abelian group axioms across all $10^3 = 1{,}000$ triples | $P + Q = Q + P$ and $(P + Q) + R = P + (Q + R)$ with zero exceptions | `triples = 1000`, `comm_viols = 0`, `assoc_viols = 0` | PASS |
| Singular nodal cubic $y^2 = x^3 + x^2$ at $(0, 0)$ | Vanishing gradient $\nabla F(0, 0) = (0, 0)$ yields undefined tangent slope | `sing_grad = (0, 0)` | PASS |

## 3. Boundary Conditions and Counterexamples

Nonsingularity ($\Delta \neq 0$) is required for the group law to extend to every affine point: on the nodal cubic $y^2 = x^3 + x^2$, both partial derivatives vanish at the node $(0, 0)$, making the doubling tangent slope $0/0$ undefined and restricting the group structure strictly to the smooth locus.

## 4. Formal Verification Summary

- **Mathlib4 (`EllipticGroupLawMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`EllipticGroupLawStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
