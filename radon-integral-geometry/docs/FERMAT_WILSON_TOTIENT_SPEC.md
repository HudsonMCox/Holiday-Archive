# Euler Totient Divisor Sum, Wilson Primality, RSA CRT & Carmichael $561$ Wall

## 1. Domain & Governing Mathematics

Three pillars of elementary modular arithmetic govern modern public-key cryptography and primality testing:

$$
\sum_{d \mid n} \varphi(d) = n \quad (\text{Gauss}), \qquad (p - 1)! \equiv -1 \pmod{p} \iff p \text{ prime} \quad (\text{Wilson}),
$$

and Euler's theorem $a^{\varphi(n)} \equiv 1 \pmod{n}$ for $\gcd(a, n) = 1$, enabling RSA encryption/decryption $m^{ed} \equiv m \pmod{pq}$ whenever $ed \equiv 1 \pmod{(p - 1)(q - 1)}$. However, Fermat's converse fails catastrophically on Carmichael numbers such as $561 = 3 \times 11 \times 17$: because $(p - 1) \mid 560$ for every prime factor $p \in \lbrace 3, 11, 17 \rbrace$ (Korselt's criterion), every single one of the $\varphi(561) = 320$ coprime bases satisfies $a^{560} \equiv 1 \pmod{561}$. Miller-Rabin breaks this wall immediately by exposing a non-trivial square root of unity: $2^{140} \equiv 67 \pmod{561}$ with $67^2 \equiv 1 \pmod{561}$ and $67 \not\equiv \pm 1$.

## 2. Pure-Rust Numerical Oracle & Honest Carmichael $561$ Fermat-Liar Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Gauss Divisor Totient Sum ($n = 1 \dots 2000$) | Exhaustive violations | $0 / 2{,}000$ violations ($100\%$ exact) |
| Wilson Primality Test ($n = 2 \dots 200$) | Exact iff across all $46$ primes & $153$ composites | $0 / 199$ violations ($100\%$ exact) |
| Exhaustive RSA-3233 Roundtrip ($n = 61 \times 53$) | All $m \in \lbrace 0, \dots, 3232 \rbrace$ ($e = 17, d = 2753$) | $3{,}233 / 3{,}233$ exact ($0$ violations) |
| Honest Carmichael $561$ Wall | Fermat liars vs. Miller-Rabin base $a = 2$ | $320 / 320$ ($100\%$) fool Fermat; MR catches $67^2 \equiv 1 \pmod{561}$ |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayFermatWilsonTotientMaster.lean`):** Machine-checked proofs of Carmichael $561 = 3 \times 11 \times 17$ Korselt divisibility, non-trivial Miller-Rabin square root $67^2 = 8 \cdot 561 + 1$, RSA-3233 key inverse, Wilson congruences, and primality refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayFermatWilsonTotientVerified.lean`):** Kernel-checked integer modular-arithmetic theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
