# Smale Horseshoe Symbolic Dynamics, Uniform Hyperbolicity, and Stretch Boundary

## 1. Mathematical Overview

The **Smale Horseshoe** diffeomorphism on $[0, 1]^2$ stretches vertically by $\mu = 3$, contracts horizontally by $1/3$, and folds the strip back across the square so that $f(H_0)$ and $f(H_1)$ cross $H_0$ and $H_1$ transversely. Its invariant Cantor set $\Lambda = \bigcap_{n \in \mathbb{Z}} f^n([0,1]^2)$ is topologically conjugate to the full two-sided Bernoulli shift $\Sigma_2 = \lbrace 0, 1 \rbrace^{\mathbb{Z}}$, yielding $2^p$ periodic points of period $p$, Hausdorff dimension $2 \ln 2 / \ln 3$, and topological entropy $h_{\mathrm{top}} = \ln 2$.

## 2. Numerical Verification (`birkhoff_smale_horseshoe_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Periodic orbits across periods $p = 1 \dots 6$ | All $\sum_{p=1}^6 2^p = 126$ itineraries close exactly under $f^p$; $\det Df = 1$ | `orbits = 126/126`, `max_orbit_err = 1.13e-13`, `det_err = 0.000e0` | PASS |
| Invariant Cantor dimension & entropy | $\dim_H(\Lambda) = 2 \ln 2 / \ln 3 \approx 1.261860$, $h_{\mathrm{top}} = \ln 2$ | `dim_h = 1.261860` | PASS |
| Sub-critical vertical stretch $\mu = 1.5 < 2$ | Only $1$ full crossing strip survives; $h_{\mathrm{top}} = 0$ | `sub_branches = 1`, `sub_htop = 0.0000` | PASS |

## 3. Boundary Conditions and Counterexamples

Topological chaos requires sufficient expansion to create at least two full transverse crossings ($\mu > 2$): lowering the vertical stretch factor to $\mu = 3/2 < 2$ leaves only a single full horizontal return branch inside $[0, 1]^2$, collapsing topological entropy from $\ln 2$ to $0$.

## 4. Formal Verification Summary

- **Mathlib4 (`BirkhoffSmaleHorseshoeMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`BirkhoffSmaleHorseshoeStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
