# Korn's First Inequality in Linear Elasticity and Rigid-Rotation Boundary

## 1. Mathematical Overview

**Korn's First Inequality** proves that every displacement field $u \in H^1_0(\Omega; \mathbb{R}^d)$ clamped on $\partial\Omega$ satisfies $\lVert \nabla u \rVert_{L^2}^2 \le 2 \lVert \varepsilon(u) \rVert_{L^2}^2$, where $\varepsilon(u) = \frac{1}{2}(\nabla u + \nabla u^T)$ is the symmetric linearized strain tensor. In 2D, integrating $\det(\nabla u)$ by parts on $H^1_0$ yields the exact identity $2\lVert \varepsilon(u) \rVert_{L^2}^2 = \lVert \nabla u \rVert_{L^2}^2 + \lVert \nabla \cdot u \rVert_{L^2}^2$.

## 2. Numerical Verification (`korn_elasticity_strain_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Divergence-free $H^1_0([0,\pi]^2)$ curl field | Exact identity $2\lVert \varepsilon \rVert^2 = \lVert \nabla u \rVert^2 + \lVert \nabla \cdot u \rVert^2$; sharp ratio $= 1.000000$ | `id_err1 = 5.68e-14`, `ratio1 = 1.000000` | PASS |
| General compressible $H^1_0([0,\pi]^2)$ field | Exact identity with strict excess $2\lVert \varepsilon \rVert^2 / \lVert \nabla u \rVert^2 = 1.772727 > 1$ | `id_err2 = 7.96e-13`, `ratio2 = 1.772727` | PASS |
| Unclamped rigid rotation $u(x, y) = (-y, x)$ | Zero symmetric strain $\lVert \varepsilon(u) \rVert_F^2 = 0$ yet $\lVert \nabla u \rVert_F^2 = 2$ | `rot_grad = 2.0000`, `rot_eps = 0.000e0` | PASS |

## 3. Boundary Conditions and Counterexamples

The Dirichlet clamping condition $u|_{\partial\Omega} = 0$ cannot be omitted: the infinitesimal rigid rotation $u(x, y) = (-y, x)$ has skew-symmetric gradient $`\nabla u = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}`$ with identically vanishing symmetric strain $\varepsilon(u) \equiv 0$ and non-zero gradient norm $\lVert \nabla u \rVert_F^2 = 2$.

## 4. Formal Verification Summary

- **Mathlib4 (`KornElasticityStrainMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`KornElasticityStrainStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
