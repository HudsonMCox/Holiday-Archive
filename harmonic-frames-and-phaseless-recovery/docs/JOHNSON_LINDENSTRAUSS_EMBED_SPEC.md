# Johnson–Lindenstrauss Rademacher Embedding, $H_{128}$ Isometry & Sub-Critical Collapse Wall

## 1. Domain & Frontier Problem
The Johnson–Lindenstrauss (JL) lemma guarantees that any $n$-point configuration in $\mathbb{R}^d$ embeds via a random $\pm 1/\sqrt{k}$ Rademacher map $\Phi \in \mathbb{R}^{k \times d}$ into $k = O(\varepsilon^{-2} \log n)$ dimensions while preserving all pairwise squared distances within $(1 \pm \varepsilon)$:

$$
(1 - \varepsilon)\lVert x_i - x_j \rVert_2^2 \le \lVert \Phi x_i - \Phi x_j \rVert_2^2 \le (1 + \varepsilon)\lVert x_i - x_j \rVert_2^2.
$$

When $k$ falls below the JL information threshold (e.g., $k = 2$), sub-Gaussian concentration breaks down completely and pairwise distances suffer severe distortion.

## 2. Exact Pure-Rust Numerical Oracle (`johnson_lindenstrauss_embed_oracle.rs`)
Across $n = 12$ unit vectors in $\mathbb{R}^{128}$ ($\binom{12}{2} = 66$ distinct pairs):
- **Exact $H_{128}$ Walsh–Hadamard Isometry Control:** Full orthogonal Sylvester $H_{128}/\sqrt{128}$ preserves all 66 pairwise distances to `max_dist_err = 9.992e-16`.
- **JL Concentration Ladder:** Distortion shrinks monotonically as $k$ increases: `k = 64 -> eps = 0.3918` (`mean = 0.9669`), `k = 256 -> eps = 0.2423` (`mean = 0.9946`), `k = 512 -> eps = 0.1543` (`mean = 1.0118`).
- **Honest Failure Wall (Sub-Critical Dimension Collapse $k = 2$):** Pairwise distortion explodes to `max_eps = 2.0258` (`13.13x` worse than $k = 512$).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayJohnsonLindenstraussEmbedMaster.lean`):** 16 machine-checked theorems covering Rademacher unbiased energy expectation, JL distortion brackets, exact power-of-two Hadamard dimensions, and the $k=2$ sub-critical wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayJohnsonLindenstraussEmbedVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
