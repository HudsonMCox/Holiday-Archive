# Khintchine's Inequality for Rademacher Sums, Haagerup $A_1 / B_4$ & $L^\infty$ Wall

## 1. Domain & Frontier Problem
Khintchine's inequality establishes universal dimension-independent equivalence between all finite $L^p$ norms ($0 < p < \infty$) of a Rademacher sum $S = \sum_{i=1}^n a_i \varepsilon_i$:

$$
A_p \lVert a \rVert_2 \le \left(\mathbb{E}\lvert S \rvert^p\right)^{1/p} \le B_p \lVert a \rVert_2,
$$

with optimal Haagerup constants $A_1 = 1/\sqrt{2}$ (attained by $a = (1, 1, 0, \dots)$) and $B_4 = 3^{1/4}$ (from exact $\mathbb{E}[S^4] = 3\lVert a \rVert_2^4 - 2\lVert a \rVert_4^4 \le 3\lVert a \rVert_2^4$). At $p = \infty$, universal equivalence breaks down completely: $\lVert S \rVert_\infty / \lVert a \rVert_2 = \sqrt{n} \to \infty$ for uniform weights.

## 2. Exact Pure-Rust Numerical Oracle (`khintchine_rademacher_oracle.rs`)
Exact enumeration over all $2^8 = 256$ sign configurations:
- **Haagerup $A_1 = 1/\sqrt{2}$ Saturation & $B_4 = 3^{1/4}$ Compliance:** Equal 2-term weights hit $1/\sqrt{2}$ to `err = 1.110e-16`; across 4 diverse 8-coordinate weight vectors, `0/4` violations, `L2_err = 0.000e0`, `E4_err = 3.638e-12`.
- **Honest Failure Wall ($L^\infty$ Non-Equivalence):** On $a = (1, \dots, 1) \in \mathbb{R}^8$, $\lVert S \rVert_\infty / \lVert a \rVert_2 = \sqrt{8} = 2.828427$ (`err = 4.441e-16`), exceeding $B_4 = 1.316$ by `2.15x` and diverging as $\sqrt{n}$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayKhintchineRademacherMomentMaster.lean`):** 16 machine-checked theorems including exact 4th-moment identity, $B_4 = 3^{1/4}$ upper bound, Jensen $L^4 \ge L^2$ proof, and the $L^\infty$ wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayKhintchineRademacherMomentVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
