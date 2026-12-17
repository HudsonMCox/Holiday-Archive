# Turan Extremal Graph Theorem, Mantel Bound & Ramsey $R(3, 3) = 6$ Wall

## 1. Domain & Governing Mathematics

Turan's theorem states that the maximum number of edges in a $K_{r+1}$-free $n$-vertex graph is attained uniquely by the balanced $r$-partite Turan graph $T(n, r)$:

$$
e(G) \le \left(1 - \frac{1}{r}\right) \frac{n^2}{2}.
$$

For $r = 2$ (Mantel's theorem), $T(n, 2) = K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ is triangle-free with $\lfloor n^2 / 4 \rfloor$ edges, and adding even a single extra edge immediately forces triangles. In Ramsey theory, the pigeonhole principle on the $5$ edges incident to a vertex in $K_6$ forces a monochromatic triangle in every $2$-coloring ($R(3, 3) = 6$), whereas $K_5$ admits a self-complementary $C_5$ $2$-coloring with zero monochromatic triangles ($R(3, 3) > 5$).

## 2. Pure-Rust Numerical Oracle & Honest Ramsey $R(3, 3) > 5$ Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Mantel $T(10, 2) = K_{5,5}$ & Turan $T(12, 3)$ | Edge count & $+1$-edge triangle jump | $E = 25$ ($0$ triangles) $\to E = 26$ ($5$ triangles!); $T(12, 3)$: $E = 48$ |
| Exhaustive Ramsey $R(3, 3) = 6$ on $K_6$ | All $2^{15} = 32{,}768$ $2$-colorings | $32{,}768 / 32{,}768$ contain a monochromatic triangle ($0$ exceptions!) |
| Honest Lower-Bound Wall ($n = 5 < R(3, 3)$) | Self-complementary $C_5$ $2$-coloring of $K_5$ | $0$ monochromatic triangles (proves $R(3, 3) > 5$!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayRamseyTuranExtremalMaster.lean`):** Machine-checked proofs of Mantel AM-GM, Turan tripartite and 4-partite bounds, pigeonhole core of $R(3, 3) = 6$, and lower-bound refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayRamseyTuranExtremalVerified.lean`):** Kernel-checked integer extremal graph & Ramsey theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
