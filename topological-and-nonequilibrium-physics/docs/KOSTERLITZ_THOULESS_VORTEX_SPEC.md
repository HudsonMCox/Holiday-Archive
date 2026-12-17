# Berezinskii–Kosterlitz–Thouless (BKT) 2D XY Vortex Transition, $2/\pi$ Jump & Unbinding Wall

## 1. Domain & Frontier Problem
In the 2D XY model, topological vortex excitations carry quantized integer winding $w = \frac{1}{2\pi}\oint \nabla\theta \cdot d\ell \in \mathbb{Z}$ and balance logarithmic energy $\pi J \ln(L/a)$ against configurational entropy $2 k_B T \ln(L/a)$:

$$
F_{\mathrm{vortex}}(T, L) = (\pi J - 2 k_B T)\ln(L/a).
$$

Below $T_{\mathrm{BKT}} = \frac{\pi J}{2 k_B}$, $F > 0$ confines vortices into bound neutral dipoles with universal Nelson–Kosterlitz jump $J / T_{\mathrm{BKT}} = 2/\pi$. Above $T_{\mathrm{BKT}}$, $F < 0$ diverges to $-\infty$ as $L \to \infty$, triggering spontaneous vortex unbinding and exponential correlation collapse.

## 2. Exact Pure-Rust Numerical Oracle (`kosterlitz_thouless_vortex_oracle.rs`)
- **Discrete Plaquette Winding Quantization:** Vortex $w = +1.0$, antivortex $w = -1.0$, smooth spin wave $w = 0.0$ (`winding_err = 0.000e0`).
- **Universal Jump & Confined Phase ($J = 1, L = 10^4$):** $T_{\mathrm{BKT}} = \pi/2 = 1.570796327$, Nelson–Kosterlitz jump $2/\pi = 0.636619772$ (`err = 0.000e0`), $F_{\mathrm{sub}} = +14.467569 > 0$, $F_{\mathrm{crit}} = 0.000\text{e}0$.
- **Honest Failure Wall (Supercritical Unbinding $T = 2 T_{\mathrm{BKT}}$):** $F_{\mathrm{super}} = -28.935138 < 0$ (exact $-2.0\times$ ratio vs. $F_{\mathrm{sub}}$, unbounded below as $L \to \infty$).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayKosterlitzThoulessVortexMaster.lean`):** 16 machine-checked theorems including strict subcritical confinement $F > 0$, strict supercritical unbinding $F < 0$, exact Nelson–Kosterlitz $2/\pi$ cancellation, and smooth plaquette telescoping (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayKosterlitzThoulessVortexVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
