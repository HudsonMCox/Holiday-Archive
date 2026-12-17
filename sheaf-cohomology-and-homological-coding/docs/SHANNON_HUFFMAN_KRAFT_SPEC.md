# Shannon Source Coding Entropy, Kraft-McMillan Equality, Huffman Optimality & Wall

## 1. Domain & Governing Mathematics

Every uniquely decodable binary code with codeword lengths $\ell_1, \dots, \ell_m$ must obey the Kraft-McMillan inequality

$$
\sum_{i=1}^m 2^{-\ell_i} \le 1,
$$

which combined with Gibbs's inequality enforces Shannon's Source Coding Theorem on expected bit length $L = \sum_i p_i \ell_i$:

$$
H(p) = -\sum_{i=1}^m p_i \log_2 p_i \le L_{\mathrm{Huffman}} < H(p) + 1.
$$

For dyadic distributions $p_i = 2^{-\ell_i}$, Huffman coding attains zero redundancy ($L = H(p)$ identically) and saturates Kraft's inequality ($\sum 2^{-\ell_i} = 1$). Attempting to push $L < H(p)$ inevitably violates $\sum 2^{-\ell_i} > 1$, making unique decodability impossible.

## 2. Pure-Rust Numerical Oracle & Honest Sub-Entropy Kraft Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Dyadic Source $[1/2, 1/4, 1/8, 1/16, 1/16]$ | Entropy $H$, Huffman $L$, Kraft sum | $H = L = 1.875000$ bits (gap $0.00\mathrm{e}0$), Kraft $= 1.000000$ (err $0.00\mathrm{e}0$) |
| Skewed 8-Symbol Source | $H \le L < H + 1$ & savings vs. fixed 3-bit | $2.429826 \le 2.490000 < 3.429826$ ($17.00\%$ savings) |
| Honest Sub-Entropy Kraft Wall ($[1, 1, 2, 2, 3]$) | $L < H$ vs. Kraft sum | $L = 1.3125 < 1.8750$ forces Kraft $= 13/8 = 1.6250 > 1.0$ (impossible!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayShannonHuffmanKraftMaster.lean`):** Machine-checked proofs of dyadic Kraft saturation and zero-redundancy length $15/8$, skewed Huffman $17\%$ savings, leaf-split invariance, and sub-entropy Kraft refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayShannonHuffmanKraftVerified.lean`):** Kernel-checked integer Kraft-McMillan & Huffman theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
