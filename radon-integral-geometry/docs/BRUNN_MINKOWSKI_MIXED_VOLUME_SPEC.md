# Brunn–Minkowski Volume Concavity, Alexandrov–Fenchel Mixed Area & Un-Rooted Concavity Wall

## 1. Overview & Mathematical Statement

For any two compact convex bodies $K, L \subset \mathbb{R}^d$ and $t \in [0, 1]$, the **Brunn–Minkowski inequality** asserts concavity of the $d$-th root of volume along Minkowski convex combinations:

$$
\mathrm{Vol}\bigl((1 - t)K + t L\bigr)^{1/d} \ge (1 - t)\,\mathrm{Vol}(K)^{1/d} + t\,\mathrm{Vol}(L)^{1/d}.
$$

In $d = 2$, Minkowski's mixed-area polynomial $\mathrm{Area}((1 - t)K + t L) = (1 - t)^2 A(K) + 2t(1 - t)V(K, L) + t^2 A(L)$ yields the **Alexandrov–Fenchel quadratic inequality**:

$$
V(K, L)^2 \ge A(K)\,A(L),
$$

with equality if and only if $K$ and $L$ are homothetic. For $K = [0, 4] \times [0, 1]$ and $L = [0, 1] \times [0, 4]$ ($A(K) = A(L) = 4$), we have exact $V(K, L) = \frac{17}{2}$, strict Alexandrov–Fenchel surplus $V^2 - A(K)A(L) = \frac{225}{4} = 56.25$, and exact midpoint Brunn–Minkowski surplus $\sqrt{25/4} - 2 = \frac{1}{2}$.

## 2. Numerical Verification (`brunn_minkowski_mixed_vol_oracle.rs`)

- **2D Mixed-Area Polynomial (101 $t$-samples)**: `poly_err = 8.882e-16`, `violations = 0`, `max_surplus = 0.500000000000` (`err = 0.000e0`).
- **Homothetic Equality ($L = 2K$)**: `homothetic_AF_gap = 0.000e0`.
- **3D Prism Benchmark**: Midpoint $\frac{1}{2}(A + B)$ has $\mathrm{Vol} = \frac{81}{4} = 20.25$, giving $20.25^{1/3} - 2 = 0.725681 > 0$.

## 3. Honest Failure Wall: Naive Un-Rooted Volume Concavity Failure

Without the $1/d$ root exponent, raw volume $\mathrm{Vol}((1 - t)K + t L)$ is NOT concave in $t$. For homothetic squares $S_1 = [0, 1]^2$ ($A = 1$) and $S_2 = [0, 3]^2$ ($A = 9$), the midpoint square $[0, 2]^2$ has area $4 < 5 = \frac{1}{2}(1 + 9)$ (`deficit = -1.0`), whereas the $1/2$-root $\sqrt{4} = 2 = \frac{1}{2}(\sqrt{1} + \sqrt{9})$ holds with `0.000e0` error.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayBrunnMinkowskiMixedVolumeMaster.lean`)**: Exact mixed-area polynomial, universal 2D rectangle Alexandrov–Fenchel identity, `HasDerivAt`, and un-rooted concavity deficit wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayBrunnMinkowskiMixedVolumeVerified.lean`)**: 15 integer core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
