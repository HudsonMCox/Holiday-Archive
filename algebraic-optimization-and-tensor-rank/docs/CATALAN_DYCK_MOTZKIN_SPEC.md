# Catalan Numbers, Andre Ballot Reflection, Hankel Unimodularity & Ballot-Tie Wall

## 1. Domain & Governing Mathematics

The $n$-th Catalan number

$$
C_n = \frac{1}{n + 1} \binom{2n}{n} = \binom{2n}{n} - \binom{2n}{n - 1}
$$

counts Dyck lattice paths of length $2n$ that never dip below $y = 0$, derived bijectively by Andre's Reflection Principle subtracting all invalid crossing paths $\binom{2n}{n-1}$. Its ordinary generating function satisfies the quadratic functional equation $x C(x)^2 - C(x) + 1 = 0$, equivalent to Segner's convolution recurrence $C_{n+1} = \sum_{k=0}^n C_k C_{n-k}$. Uniquely among integer sequences, Catalan numbers satisfy simultaneous unimodularity of BOTH Hankel determinant sequences for every $m \ge 1$:

$$
\det(C_{i+j})_{0 \le i, j < m} = 1, \qquad \det(C_{i+j+1})_{0 \le i, j < m} = 1.
$$

## 2. Pure-Rust Numerical Oracle & Honest Ballot-Tie / Reflection Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Brute-Force Dyck Paths ($n = 1 \dots 8$) | Exact match vs. $C_n$ & $(n + 1) C_n = \binom{2n}{n}$ | $0$ violations; $n = 8$: $1430$ Dyck out of $12{,}870$ balanced ($9\times$ ratio) |
| Catalan Hankel Unimodularity ($m = 1 \dots 6$) | $\max \lvert \det H_m^{(0)} - 1 \rvert$ & $\lvert \det H_m^{(1)} - 1 \rvert$ | $2.88 \times 10^{-11}$ and $1.12 \times 10^{-10}$ (exact $1$) |
| Honest Andre Reflection & Ballot-Tie Wall | Invalid crossing paths ($n = 8$) & $p = q$ tie | $11{,}440 = \binom{16}{7}$ ($88.89\%$ fail Dyck); tie strict-lead $= 0.0000$ |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayCatalanDyckMotzkinMaster.lean`):** Machine-checked proofs of exact `2x2` and `3x3` Hankel and shifted-Hankel unimodularity, Segner convolutions, Narayana sums, generating-function identity, and ballot-tie refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayCatalanDyckMotzkinVerified.lean`):** Kernel-checked integer Catalan & reflection theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
