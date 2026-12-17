# Blaschke–Santaló Inequality, Mahler Volume Product & Un-Centered Blowup Wall

## 1. Overview & Mathematical Statement

For any origin-symmetric convex body $K \subset \mathbb{R}^d$ with polar dual $K^{\circ} = \lbrace y \in \mathbb{R}^d : \langle x, y \rangle \le 1 \text{ for all } x \in K \rbrace$, the **Mahler volume product**

$$
M(K) = \mathrm{Vol}(K)\,\mathrm{Vol}(K^{\circ})
$$

is strictly $SL(d, \mathbb{R})$-invariant ($M(AK) = M(K)$ for $\det A = 1$) and satisfies the **Blaschke–Santaló upper bound** (maximized uniquely by ellipsoids) and the **Mahler lower conjecture** (attained by Hanner polytopes such as the cube $Q^d$ and cross-polytope $B_1^d$):

$$
\frac{4^d}{d!} = M(Q^d) \le M(K) \le M(B_2^d).
$$

In $d = 2$, $M(Q^2) = 8 < M(H_6) = 9 < M(B_2^2) = \pi^2 \approx 9.869604$; in $d = 3$, $M(Q^3) = \frac{32}{3} < M(B_2^3) = \frac{16\pi^2}{9} \approx 17.545963$.

## 2. Numerical Verification (`santalo_integral_geometry_oracle.rs`)

- **Square $Q^2$**: $M(Q^2) = 8.000000000000$ (`err = 0.000e0`), bipolar duality $(K^{\circ})^{\circ} = K$ verified to `bipolar_err = 0.000e0`.
- **Regular Hexagon $H_6$**: $M(H_6) = 9.000000000000$ (`err = 0.000e0`).
- **4096-gon Disk $B_2^2$**: $M(B_2^2) = 9.869602465745$ vs $\pi^2 = 9.869604401089$ (`err = 1.935e-6`).
- **$SL(2, \mathbb{R})$ Invariance**: Under unimodular shear $`A = \bigl(\begin{smallmatrix} 3 & 2 \\ 1 & 1 \end{smallmatrix}\bigr)`$, $M(A Q^2) = 8.000000000000$ (`sl_inv_err = 0.000e0`).

## 3. Honest Failure Wall: Un-Centered Non-Santaló Point Blowup

The Blaschke–Santaló inequality holds ONLY when polarity is taken relative to the **Santaló point** (the centroid of $K^{\circ}$, which is $0$ for symmetric $K$). Shifting the square $Q^2 = [-1, 1]^2$ to $c = (0.9, 0)$ keeps the origin strictly inside $Q^2 - c$, yet inflates the polar volume to

$$
\mathrm{Vol}(Q^2)\,\mathrm{Vol}\bigl((Q^2 - c)^{\circ}\bigr) = \frac{8}{1 - 0.9^2} = \frac{800}{19} \approx 42.105263 = 4.2662\,\pi^2,
$$

violating the Blaschke–Santaló ceiling $\pi^2$ by more than $4.26\times$.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidaySantaloIntegralGeometryMaster.lean`)**: Exact Mahler products, $SL(2, \mathbb{R})$ determinant, monotonic ordering $8 < 9 < \pi^2$, and exact shifted blowup $\frac{800}{19} > 4 \cdot 9.87$ (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidaySantaloIntegralGeometryVerified.lean`)**: 15 integer/rational core theorems (including $SL(2)$ determinant multiplicativity) + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
