# Kruskal–Katona Shadow Minimization, Colex Extremality & Disjoint-Support Explosion Wall

## 1. Domain & Frontier Problem
The Kruskal–Katona theorem determines the exact minimum possible $(k-1)$-shadow $\lvert \partial \mathcal{F} \rvert$ of any $k$-uniform hypergraph $\mathcal{F}$ of size $m$, attained by the initial segment of length $m$ in colexicographic order. Writing $m = \binom{a_k}{k} + \binom{a_{k-1}}{k-1} + \dots$, the exact minimum shadow is

$$
\lvert \partial \mathcal{F} \rvert \ge \binom{a_k}{k - 1} + \binom{a_{k-1}}{k - 2} + \dots
$$

Spread-out pairwise-disjoint families shatter colex compactness and inflate the shadow to its trivial upper bound $k \cdot m$.

## 2. Exact Pure-Rust Combinatorial Oracle (`kruskal_katona_shadow_oracle.rs`)
- **Colexicographic $k = 3$ Exact Shadows:** $m = 4 \to 6$, $m = 10 \to 10$, cascade $m = 13 = \binom{5}{3}+\binom{3}{2} \to 13 = \binom{5}{2}+\binom{3}{1}$, $m = 20 \to 15$; `0/16` violations across non-colex shifted families.
- **Honest Failure Wall (Pairwise-Disjoint 4-Triples):** 4 disjoint triples explode the 2-shadow to $4 \times 3 = 12$ (`2.0x` the Kruskal–Katona minimum `6`).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayKruskalKatonaShadowMaster.lean`):** 16 machine-checked theorems including exact Mathlib binomial cascade identities, general $3\binom{n}{3} = (n-2)\binom{n}{2}$, incidence lower bound, and the $2\times$ disjoint explosion wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayKruskalKatonaShadowVerified.lean`):** 18 theorems (15 combinatorial invariants + 3 Holiday Mode-1 SOS PSD certificates).
