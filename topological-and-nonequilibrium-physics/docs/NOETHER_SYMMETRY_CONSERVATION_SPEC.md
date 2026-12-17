# Noether's Theorem (Symmetry Conservation Laws) & Parametric Breaking Wall

## 1. Domain & Governing Mathematics

Emmy Noether's First Theorem establishes an exact bijection between continuous variational symmetries of a Lagrangian $L(q, \dot{q}, t)$ and conserved currents:

$$
\begin{aligned}
\text{Translation } r_i \mapsto r_i + a &\iff \mathbf{P} = \sum_i m_i \dot{\mathbf{r}}_i = \text{const}, \\
\text{Rotation } \mathrm{SO}(2) &\iff L = \sum_i m_i (x_i \dot{y}_i - y_i \dot{x}_i) = \text{const}, \\
\text{Time shift } t \mapsto t + \epsilon &\iff E = T + V = \text{const}.
\end{aligned}
$$

Breaking any individual symmetry selectively destroys its conjugate invariant: an anisotropic potential $V = \frac{1}{2}(x^2 + 4 y^2)$ breaks $\mathrm{SO}(2)$ rotation (yielding nonzero torque $-3 x y$) while conserving $E$, whereas explicit time-dependent parametric pumping $k(t) = 1 + 0.5 \sin(2t)$ breaks time-translation symmetry and injects massive energy drift.

## 2. Pure-Rust Numerical Oracle & Honest Symmetry-Breaking Walls

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Symmetric 2-Body Central Spring ($10{,}000$ Verlet steps) | $\max \lvert \Delta \mathbf{P} \rvert$ / $\max \lvert \Delta L \rvert$ / $\max \lvert \Delta E \rvert$ | $6.96 \times 10^{-14}$ / $1.48 \times 10^{-13}$ / $1.15 \times 10^{-5}$ |
| Anisotropic Oscillator (breaks $\mathrm{SO}(2)$, keeps $t$-shift) | $\max \lvert \Delta E \rvert$ vs. $\max \lvert \Delta L \rvert$ | $E$ conserved ($2.32 \times 10^{-6}$) vs. $L$ broken ($1.7433$) |
| Honest Parametric Pumping Wall ($k(t) = 1 + 0.5 \sin(2t)$) | Mechanical energy drift $\max \lvert \Delta E \rvert$ | $6.9469$ ($13.9\times$ initial energy — Noether $E$ destroyed!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayNoetherSymmetryConservationMaster.lean`):** Machine-checked proofs of translation invariance, Newton's third law, exact central-force torque cancellation, $\mathrm{SO}(2)$ norm preservation, Legendre-Hamiltonian identity, and symmetry-breaking refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayNoetherSymmetryConservationVerified.lean`):** Kernel-checked integer Noether conservation theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
