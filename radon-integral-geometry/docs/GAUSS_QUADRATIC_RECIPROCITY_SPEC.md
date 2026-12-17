# Gauss Quadratic Reciprocity Law, Euler Criterion & Composite Jacobi Trap

## 1. Domain & Governing Mathematics

For all distinct odd primes $p, q$, Gauss's Law of Quadratic Reciprocity relates the Legendre symbols $\left(\frac{p}{q}\right) \equiv p^{(q-1)/2} \pmod{q}$ via

$$
\left(\frac{p}{q}\right) \left(\frac{q}{p}\right) = (-1)^{\frac{p - 1}{2} \cdot \frac{q - 1}{2}},
$$

together with the two supplements $\left(\frac{-1}{p}\right) = (-1)^{(p-1)/2}$ and $\left(\frac{2}{p}\right) = (-1)^{(p^2 - 1)/8}$. Crucially, extending the Legendre symbol multiplicatively to composite moduli yields the Jacobi symbol, where $\left(\frac{a}{n}\right) = +1$ is necessary but NOT sufficient for $a$ to be a quadratic residue modulo $n$: for $n = 15 = 3 \times 5$, $\left(\frac{2}{15}\right) = \left(\frac{2}{3}\right)\left(\frac{2}{5}\right) = (-1)(-1) = +1$, yet $x^2 \equiv 2 \pmod{15}$ has zero solutions.

## 2. Pure-Rust Numerical Oracle & Honest Composite Jacobi Trap

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Exhaustive Gauss QR (all $990$ odd prime pairs $< 200$) | QR, 1st-Supplement & 2nd-Supplement violations | $0 / 990$, $0 / 45$, $0 / 45$ ($100\%$ exact!) |
| $\mathbb{F}_{101}$ Residue Partition & Multiplicativity | QR / QNR split & $10{,}000$ product pairs | Exact $50 / 50$ split; $0 / 10{,}000$ multiplicativity violations |
| Honest Composite Jacobi Trap ($n = 15, a = 2$) | Jacobi $(2 / 15)$ vs. actual roots of $x^2 \equiv 2 \pmod{15}$ | Jacobi $= (-1)(-1) = +1$ yet $0 / 15$ solutions! |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayGaussQuadraticReciprocityMaster.lean`):** Machine-checked proofs of exact pair counts, first/second supplement parity exponents, $(2k+1)^2 - 1 = 4k(k+1)$, Euler sign identities, and composite Jacobi refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayGaussQuadraticReciprocityVerified.lean`):** Kernel-checked universal proofs that $x^2 \not\equiv 2 \pmod{3}$, $x^2 \not\equiv 2 \pmod{5}$, and $x^2 \not\equiv 2 \pmod{15}$ for all $x \in \mathbb{N}$ despite $(2/15) = +1$, paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
