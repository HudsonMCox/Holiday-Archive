# Erdős–Ko–Rado Extremal Intersecting Families, Hilton–Milner & Sub-Critical $n < 2k$ Wall

## 1. Domain & Frontier Problem
The Erdős–Ko–Rado (EKR) theorem bounds the maximum cardinality of a pairwise intersecting family $\mathcal{F} \subseteq \binom{[n]}{k}$ whenever $n \ge 2k$:

$$
\lvert \mathcal{F} \rvert \le \binom{n - 1}{k - 1} = \frac{k}{n}\binom{n}{k},
$$

proved via Katona's cyclic-order double-counting and uniquely attained (for $n > 2k$) by stars $\mathcal{S}_x = \lbrace A : x \in A \rbrace$. Forbidding a common element drops the maximum strictly to the Hilton–Milner bound $1 + \binom{n-1}{k-1} - \binom{n-k-1}{k-1}$. Conversely, in the sub-critical regime $n < 2k$, the pigeonhole principle forces every pair of $k$-subsets to intersect, shattering the EKR star bound.

## 2. Exact Pure-Rust Combinatorial Oracle (`erdos_ko_rado_oracle.rs`)
- **EKR Star ($n = 8, k = 3$):** Out of $\binom{8}{3} = 56$ subsets, star $\mathcal{S}_0$ achieves exact $\lvert \mathcal{S}_0 \rvert = \binom{7}{2} = 21$ with `0` disjoint pairs across all $210$ pairs, matching Katona's cyclic slice ceiling `3 = k`.
- **Hilton–Milner Non-Trivial Family:** $\lvert \mathrm{HM} \rvert = 16 < 21$ (strict gap `5`), `0` disjoint pairs, empty global intersection (`common_elem_mask = 0`).
- **Honest Failure Wall (Sub-Critical $n = 5 < 2k = 6$):** All $\binom{5}{3} = 10$ subsets mutually intersect (`0` disjoint pairs), exceeding the EKR star formula $\binom{4}{2} = 6$ by `+4`.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayErdosKoRadoIntersectingMaster.lean`):** 16 machine-checked theorems including the general Mathlib binomial Katona identity `Nat.choose n k * k = n * Nat.choose (n - 1) (k - 1)`, Hilton–Milner gap, and sub-critical pigeonhole wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayErdosKoRadoIntersectingVerified.lean`):** 18 theorems (15 combinatorial invariants + 3 Holiday Mode-1 SOS PSD certificates).
