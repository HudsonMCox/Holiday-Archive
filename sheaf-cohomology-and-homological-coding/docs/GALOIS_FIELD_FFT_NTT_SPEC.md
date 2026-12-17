# Exact Number-Theoretic Transform (NTT) over $\mathbb{F}_{998244353}$ & Non-NTT Prime Boundary Analysis

## Mathematical Formulation

Over the Proth prime field $\mathbb{F}_p$ with $p = 998{,}244{,}353 = 119 \cdot 2^{23} + 1$ and primitive root $g = 3$, the multiplicative group $\mathbb{F}_p^{\times}$ contains exact primitive $N$-th roots of unity $\omega_N = g^{(p-1)/N}$ for every power of two $N \le 2^{23}$ ($\omega_N^N = 1$, $\omega_N^{N/2} = -1$). The Cooley–Tukey radix-2 **Number-Theoretic Transform (NTT)** computes exact cyclic convolution in $\mathcal{O}(N \log N)$ field operations with **zero floating-point rounding error**, obeying the exact finite-field Parseval identity

$$
\sum_{k=0}^{N-1} \widehat{a}_k\,\widehat{a}_{(N-k)\bmod N} \equiv N \sum_{j=0}^{N-1} a_j^2 \pmod{p}.
$$

## Failure-Wall Controls

1. **Non-NTT-Friendly Prime Wall ($q = 10^9 + 7$):** Since $q - 1 = 2 \cdot 500{,}000{,}003$, the 2-adic valuation is $v_2(q - 1) = 1$ ($q \equiv 3 \pmod 4$) and $(-1)^{(q-1)/2} \equiv -1 \pmod q$. Therefore $\mathbb{F}_q$ contains **no 4th, 8th, or 256th root of unity**, obstructing radix-2 NTT completely.
2. **Cyclic Wrap-Around Aliasing Wall:** Multiplying two degree-$255$ polynomials with an unpadded length-$256$ NTT wraps $x^{256} \equiv 1$, corrupting the constant term from $c_0^{\mathrm{lin}} = 13 \cdot 19 = 247$ to $c_0^{\mathrm{cyc}} = 56{,}332{,}224$.

## Verification Summary

- **Pure-Rust Oracle (`galois_field_fft_ntt_oracle.rs`):** `mod = 998244353`, `omega256 = 476477967`, `w_half_is_neg1 = true`, `conv_mismatches = 0/256`, `parseval_match = true`; walls `v2_good = 23` vs `v2_bad = 1`, `bad_q_euler_neg1_is_neg1 = true`, `linear_c0 = 247` vs `cyclic_c0 = 56332224`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
