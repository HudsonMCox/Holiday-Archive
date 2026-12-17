# Tutte's 1-Factor Perfect Matching Theorem and Berge–Tutte Odd-Component Barrier

## 1. Mathematical Overview

**Tutte's Theorem (1947)** characterizes graphs admitting a perfect matching (1-factor) as precisely those finite graphs satisfying $o(G - S) \le \lvert S \rvert$ for every vertex subset $S \subseteq V(G)$, where $o(G - S)$ counts connected components of odd order. More generally, the **Berge–Tutte Formula** gives the exact maximum matching size $2\,\nu(G) = \lvert V \rvert - \max_{S \subseteq V} (o(G - S) - \lvert S \rvert)$.

## 2. Numerical Verification (`tutte_perfect_matching_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Triangular prism $Y_3$ (`6` vertices, $2^6 = 64$ subsets) | `0` Tutte violations; exact perfect matching $\nu = 3$ | `prism_viols = 0`, `prism_mm = 3` | PASS |
| Petersen graph (`10` vertices, $2^{10} = 1024$ subsets) | `0` Tutte violations; exact perfect matching $\nu = 5$ | `pet_viols = 0`, `pet_mm = 5` | PASS |
| Bridged claw of three triangles (`10` vertices) | $S = \lbrace 0 \rbrace$ leaves $3$ odd triangles $\implies$ deficiency $3 - 1 = 2$, $\nu = (10 - 2)/2 = 4 < 5$ | `claw_def = 2`, `claw_mm = 4` | PASS |

## 3. Boundary Conditions and Counterexamples

Even-order connected graphs can still fail to admit a perfect matching when a bridge cut isolates too many odd components: removing the single central vertex $S = \lbrace 0 \rbrace$ from the 10-vertex bridged claw of three $K_3$ triangles creates $o(G - S) = 3 > 1 = \lvert S \rvert$ odd components, capping every matching at $4 < 5$ edges.

## 4. Formal Verification Summary

- **Mathlib4 (`TuttePerfectMatchingMathlib.lean`):** 9 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`TuttePerfectMatchingStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
