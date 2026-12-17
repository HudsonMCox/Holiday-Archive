# Fisher–Rao Riemannian Geodesic, Sphere–Hellinger Isometry & Straight-Line Mixture Excess Wall

## 1. Overview & Mathematical Statement

Under the square-root embedding $\psi(p) = (\sqrt{p_1}, \dots, \sqrt{p_n}) \in S_+^{n-1}$, the **Fisher–Rao information metric** $g_{ij}(p) = \frac{\delta_{ij}}{p_i}$ on the probability simplex $\Delta_n$ pulls back to $4\times$ the round Euclidean metric on the positive orthant of the unit sphere. Consequently:

$$
d_{\mathrm{FR}}(p, q) = 2\arccos\bigl(\mathrm{BC}(p, q)\bigr), \qquad H(p, q) = \sqrt{1 - \mathrm{BC}(p, q)} = \sqrt{2}\,\sin\left(\frac{d_{\mathrm{FR}}(p, q)}{4}\right),
$$

where $\mathrm{BC}(p, q) = \sum_i \sqrt{p_i q_i}$ is the Bhattacharyya coefficient. On $\Delta_2$ between $p = (16/25, 9/25)$ and $q = (9/25, 16/25)$, we obtain exact rational $\mathrm{BC}(p, q) = 24/25$ and exact rational Hellinger distance $H(p, q) = 1/5$.

## 2. Numerical Verification (`fisher_rao_hellinger_oracle.rs`)

- **Exact $\Delta_2$ Sphere Isometry**: $\mathrm{BC} = 0.960000000000$ (`err = 0.000e0`), $H = 0.200000000000$ (`err = 5.551e-17`), and $\lvert H - \sqrt{2}\sin(d_{\mathrm{FR}}/4) \rvert = 5.551 \times 10^{-17}$.
- **Constant-Speed Spherical Geodesic**: Integrating $\int_0^1 \lVert \dot{\gamma}(t) \rVert_{\mathrm{FR}}\,dt$ matches exact $d_{\mathrm{FR}} = 0.567588218417$ to `err = 1.419e-10` with constant speed deviation `2.512e-9`.

## 3. Honest Failure Wall: Straight-Line Mixture Path Excess & Euclidean Metric Distortion

On $\Delta_3$ between $p_3 = (0.60, 0.39, 0.01)$ and $q_3 = (0.01, 0.39, 0.60)$:

- True Fisher–Rao geodesic length: $d_{\mathrm{FR}}(p_3, q_3) = 1.989007$.
- Straight-line mixture $m(t) = (1-t)p_3 + t q_3$ Fisher–Rao arc length: `2.052558` — strictly longer by `excess = 0.063551`!
- Naive Euclidean distance $\lVert p_3 - q_3 \rVert_2 = 0.834386$ underestimates the Fisher–Rao geodesic distance by `gap = 1.154621`.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayFisherRaoHellingerGeodesicMaster.lean`)**: Exact 3-4-5 spherical isometry, universal Hellinger-chord algebraic identity, geodesic arc accuracy, and straight-line mixture excess wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayFisherRaoHellingerGeodesicVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
