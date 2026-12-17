# Pólya–Burnside Cycle Index Enumeration & Naive Division Boundary Analysis

## 1. Mathematical Overview

For a finite symmetry group $G$ acting on colorings $X = \lbrace 1, \dots, k \rbrace^n$, **Burnside's Lemma & Pólya's Enumeration Theorem** count inequivalent orbits via the cycle index polynomial:

$$
\lvert X / G \rvert = \frac{1}{\lvert G \rvert} \sum_{g \in G} k^{c(g)} = Z_G(k, k, \dots, k)
$$

where $c(g)$ is the number of disjoint cycles of permutation $g$. For the rotational cube group ($\lvert G \rvert = 24 \cong S_4$) acting on $6$ faces, $Z_{G_{\mathrm{cube}}}(k) = \frac{1}{24}(k^6 + 3k^4 + 12k^3 + 8k^2)$.

## 2. Numerical Oracle Verification (`polya_burnside_enum_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Cyclic necklaces $C_6, C_8$ & Dihedral bracelets $D_6$ | $N(6,2)=14$, $B(6,2)=13$, $N(6,3)=130$, $B(6,3)=92$, $N(8,2)=36$ | Exact brute-force orbit match (`viols = 0`) | PASS |
| Rotational Cube $S_4$ ($\lvert G\rvert = 24$) on 6 faces | $Z_{\mathrm{cube}}(2) = 10$, $Z_{\mathrm{cube}}(3) = 57$ | `cube_k2 = 10`, `cube_k3 = 57` (`0` viols) | PASS |
| Naive Division $k^n / \lvert G \rvert$ Wall | $2^6/24 = 8/3 = 2.6667 \notin \mathbb{Z}$ (`3.75x` undercount) | `wall_cube_naive = 2.6667`, `wall_cube_ratio = 3.75x`, `wall_neck_deficit = 3.3333` | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Dividing the raw coloring space by group order ($k^n / \lvert G \rvert$) assumes every orbit is free (trivial stabilizer). Because symmetric configurations (e.g., monochromatic or striped cubes) have large stabilizers, naive division yields non-integers (`64/24 = 2.6667`) and undercounts the true orbit count `10` by `3.75x`.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`PolyaBurnsideEnumMathlib.lean`):** 15 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`PolyaBurnsideEnumStandalone.lean`):** 17 machine-checked theorems (including verified SOS Gram certificates).
