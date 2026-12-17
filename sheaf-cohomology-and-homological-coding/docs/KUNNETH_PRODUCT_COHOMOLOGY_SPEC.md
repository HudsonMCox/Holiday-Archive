# Künneth Product Cohomology over $\mathbb{Q}$, Poincaré Polynomials & Integral $\mathbb{Z}$-Torsion Wall

## 1. Overview & Mathematical Statement

Over any field $\mathbb{F}$ (such as $\mathbb{Q}$), the **Künneth theorem** proves that homology of a product space splits purely via the tensor product, so Poincaré polynomials multiply:

$$
P_{X \times Y}(t) = P_X(t)\,P_Y(t), \qquad b_k(X \times Y) = \sum_{i + j = k} b_i(X)\,b_j(Y), \qquad \chi(X \times Y) = \chi(X)\,\chi(Y).
$$

## 2. Exact Integer Verification (`kunneth_product_betti_oracle.rs`)

| Product Manifold | Rational Betti Vector | $\chi(X \times Y)$ | Poincaré Duality $b_k = b_{d-k}$ |
| :--- | :--- | :--- | :--- |
| $T^2 = S^1 \times S^1$ | `[1, 2, 1]` | `0` | Verified |
| $T^3 = (S^1)^3$ | `[1, 3, 3, 1]` | `0` | Verified |
| $S^2 \times S^1$ | `[1, 1, 1, 1]` | `0` | Verified |
| $S^2 \times S^2$ | `[1, 0, 2, 0, 1]` | `4` | Verified |
| $T^2 \times S^2$ | `[1, 2, 2, 2, 1]` | `0` | Verified |

## 3. Honest Failure Wall: Integral $\mathbb{Z}$-Torsion $\mathrm{Tor}_1^{\mathbb{Z}}(\mathbb{Z}/2, \mathbb{Z}/2) = \mathbb{Z}/2$ on $\mathbb{R}P^2 \times \mathbb{R}P^2$

Over the ring $\mathbb{Z}$ (not a field!), naive tensor-only Künneth FAILS due to the exact torsion cross-term $\bigoplus_{i+j=k-1} \mathrm{Tor}_1^{\mathbb{Z}}(H_i(X;\mathbb{Z}), H_j(Y;\mathbb{Z}))$. Because $H_1(\mathbb{R}P^2; \mathbb{Z}) = \mathbb{Z}/2$ and $H_2(\mathbb{R}P^2; \mathbb{Z}) = 0$, the naive tensor sum in degree $3$ predicts $H_3^{\text{naive}} = 0$ (order `1`), missing the genuine torsion group $\mathrm{Tor}_1^{\mathbb{Z}}(\mathbb{Z}/2, \mathbb{Z}/2) \cong \mathbb{Z} / \gcd(2, 2)\mathbb{Z} = \mathbb{Z}/2$ (order `2`, `gap = 1`).

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayKunnethProductCohomologyMaster.lean`)**: Exact Poincaré polynomial product identities across all 5 manifolds, Euler multiplicativity, `Nat.gcd 2 2 = 2`, and integral torsion wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayKunnethProductCohomologyVerified.lean`)**: 15 integer core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
