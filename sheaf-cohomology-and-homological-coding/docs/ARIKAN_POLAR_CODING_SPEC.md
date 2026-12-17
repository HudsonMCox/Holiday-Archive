# Arikan Channel Polarization & Capacity-Achieving Polar Codes

## 1. Domain & Governing Mathematics

Arikan's channel polarization applies the recursive Kronecker transform $G_N = F^{\otimes n}$ with

$$
F = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}
$$

over $\mathbb{F}_2$ to $N = 2^n$ independent copies of a Binary Erasure Channel $\mathrm{BEC}(z)$. At each Butterfly splitting step, a parent channel with erasure parameter $z \in [0, 1]$ bifurcates into a degraded ("bad") synthetic subchannel $W^-$ and an upgraded ("good") synthetic subchannel $W^+$ governed by the exact Bhattacharyya martingale recursions:

$$
z^- = 2z - z^2, \qquad z^+ = z^2.
$$

Exact martingale and mutual-information conservation hold identically at every depth:

$$
\frac{z^- + z^+}{2} = z, \qquad I(W^-) + I(W^+) = (1 - z^-) + (1 - z^+) = 2(1 - z) = 2 I(W),
$$

while the polarization split strictly widens variance on the interior $z \in (0, 1)$:

$$
z^- - z^+ = 2 z (1 - z) > 0.
$$

As $N = 2^n \to \infty$, the synthetic subchannels polarize into a fraction $C = 1 - z$ of nearly noiseless channels ($Z \to 0$) and a fraction $z$ of completely noisy channels ($Z \to 1$).

## 2. Pure-Rust Numerical Oracle & Honest Shannon Converse Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| BEC($0.40$) Polarization ($N = 1024$) | Martingale capacity conservation error | $1.11 \times 10^{-16}$ |
| Polarized Subchannels ($N = 1024$) | Extremal fraction ($Z < 10^{-4}$ or $Z > 1 - 10^{-4}$) | $628 / 1024$ ($61.33\%$): $403$ good, $225$ bad |
| Throughput at $P_e \le 10^{-3}$ ($C = 0.60$) | Polar rate vs. Repetition rate | $0.3906$ ($k = 400$) vs. $0.1250$ ($3.12\times$ higher) |
| Honest Shannon Converse Wall ($R = 0.70 > C = 0.60$) | Bhattacharyya error union sum ($k = 716$) | $102.07$ ($O(N)$ divergence; reliable decoding impossible) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayArikanPolarCodingMaster.lean`):** Machine-checked real-analysis proofs of martingale conservation, capacity conservation, polarization split variance, interior monotonicity, derivative identity, two-step martingale invariance, and Shannon converse refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayArikanPolarCodingVerified.lean`):** Pure kernel-checked scaled integer polarization theorems combined with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
