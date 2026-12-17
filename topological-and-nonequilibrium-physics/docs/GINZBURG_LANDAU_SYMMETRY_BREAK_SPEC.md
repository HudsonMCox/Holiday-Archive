# Ginzburg–Landau $\phi^4$ Spontaneous Symmetry Breaking, Factor-of-2 Ratio & $b < 0$ Collapse Wall

## 1. Domain & Frontier Problem
The Ginzburg–Landau $\phi^4$ free energy $F(\phi) = \frac{a}{2}\phi^2 + \frac{b}{4}\phi^4$ ($b > 0$) is the universal normal form of continuous $\mathbb{Z}_2$ symmetry-breaking phase transitions. Completing the square shows $F(\phi) = \frac{(b\phi^2 + a)^2}{4b} - \frac{a^2}{4b} \ge -\frac{a^2}{4b}$, yielding a unique symmetric minimum $\phi^\ast = 0$ for $a > 0$ ($\chi_+ = 1/a$) and two degenerate broken vacua $\phi^\ast = \pm\sqrt{-a/b}$ for $a < 0$ ($\chi_- = 1/(-2a)$) — enforcing the exact universal Landau critical susceptibility amplitude ratio $\chi_+(\lvert a \rvert)/\chi_-(-\lvert a \rvert) \equiv 2$. Flipping the quartic coupling to $b < 0$ destroys thermodynamic stability completely ($F(\phi) \to -\infty$).

## 2. Exact Pure-Rust Numerical Oracle (`ginzburg_landau_symmetry_oracle.rs`)
- **Universal Landau Critical Ratio & Condensation Energy (5 $\lvert a \rvert$ values):** $\chi_+/\chi_- = 2.0$ verified to `err = 8.882e-16`, condensation energy $-a^2/(4b)$ to `err = 2.220e-16`, stationarity gradient to `err = 4.441e-16`.
- **$\mathbb{Z}_2$ Vacuum Degeneracy ($a = -2$):** $F(+\sqrt{2}) = F(-\sqrt{2}) = -1.000000$ (`symm_err = 0.000e0`), barrier height `1.000000`.
- **Honest Failure Wall (Inverted Quartic $b = -1, a = +1$):** $F(10) = -2450.0$, $F(100) = -24{,}995{,}000.0 \to -\infty$ (unbounded below, no ground state).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayGinzburgLandauSymmetryBreakMaster.lean`):** 16 machine-checked theorems including the global complete-the-square lower bound, exact condensation energy, universal factor-of-2 ratio, and unbounded $b < 0$ divergence (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayGinzburgLandauSymmetryBreakVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
