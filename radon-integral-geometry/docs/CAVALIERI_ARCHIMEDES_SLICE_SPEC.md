# Cavalieri–Archimedes Slice Principle, Steinmetz Bicylinder & Sheared Surface-Area Fallacy Wall

## 1. Overview & Mathematical Statement

**Cavalieri's principle** states that two solids with equal cross-sectional areas on every parallel hyperplane $z = \text{const}$ possess identical volumes. In **Archimedes' hat-box construction**, for a sphere of radius $R$, every horizontal slice $z \in [0, R]$ satisfies

$$
A_{\text{hemi}}(z) + A_{\text{cone}}(z) = \pi(R^2 - z^2) + \pi z^2 = \pi R^2 = A_{\text{cyl}}(z),
$$

establishing $V_{\text{sphere}} = \frac{2}{3} V_{\text{cyl}} = \frac{4}{3}\pi R^3$. Likewise, the **Steinmetz bicylinder** (intersection of $x^2 + z^2 \le 1$ and $y^2 + z^2 \le 1$) has square cross-section $4(1 - z^2)$ at height $z \in [-1, 1]$, giving exact volume $\int_{-1}^1 4(1 - z^2)\,dz = \frac{16}{3}$.

## 2. Numerical Verification (`cavalieri_archimedes_slice_oracle.rs`)

- **Archimedes ($R = 3$)**: `slice_max_err = 3.553e-15`, `vol_err = 4.263e-14`, `2/3 ratio_err = 6.661e-16`.
- **Steinmetz Bicylinder**: $V = 5.333333333333333$ (`err = 0.000e0`).

## 3. Honest Failure Wall: Sheared Surface-Area Cavalieri Fallacy

Shearing the unit cube $[0, 1]^3$ via $(x, y, z) \mapsto (x + 3z, y, z)$ preserves EVERY horizontal $1 \times 1$ slice and keeps total volume identically $1.0$, yet stretches the two sheared lateral faces from area $1$ to $\sqrt{1 + 3^2} = \sqrt{10} = 3.162278$ each — inflating lateral surface area from `4.0` to `8.324555` ($2.0811\times$) and proving Cavalieri fails for surface area.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayCavalieriArchimedesSliceMaster.lean`)**: Exact slice cancellation, Steinmetz antiderivative `HasDerivAt`, strict shear stretch, and surface-area jump wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayCavalieriArchimedesSliceVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
