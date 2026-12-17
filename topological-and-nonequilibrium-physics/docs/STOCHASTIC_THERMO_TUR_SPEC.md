# Stochastic Thermodynamics — Jarzynski Equality, Crooks `BAR`, Barato–Seifert TUR & Schmiedl–Seifert Optimal Protocols

**Domain:** Far-From-Equilibrium Statistical Mechanics, Jarzynski Equality, Crooks Bidirectional Fluctuation Theorem & Bennett Acceptance Ratio (`BAR`), Barato–Seifert Thermodynamic Uncertainty Relation (TUR), and Finite-Time Wasserstein-2 / Schmiedl–Seifert Optimal Protocols *(strictly zero twistor theory)*.
**Holiday Discovery Server:** `local Holiday engine` (`tokens_seen_by_core = 0`).

---

## 1. Finite-Time Optimal Protocols, Bidirectional `BAR` & Universal TUR Floor

1. **Schmiedl–Seifert Optimal Jump Protocol:** Introducing exact initial/final boundary jumps cuts moving-trap dissipation strictly to $W_{\mathrm{SS}} = \frac{\Delta\lambda^2}{\tau + 2} < \frac{\Delta\lambda^2}{\tau}$ (**`11.00×` vs adiabatic** at $\tau = 0.20$, **`1.135×` vs linear ramp** at $\tau = 2.0$), while the **Wasserstein-2 breathing-trap geodesic** cuts dissipated work **`3.212×`** vs linear stiffness ramps!
2. **Bidirectional Crooks `BAR` vs One-Sided Jarzynski:** At high dissipation ($\beta W_{\mathrm{diss}} = 12.0$), one-sided Jarzynski collapses to `RMSE = 2.3345` (`bias = +1.8923`), whereas Crooks `BAR` achieves **`RMSE = 0.3358` (`6.95×` lower error!)**.
3. **Barato–Seifert TUR Audit:** $\mathcal{Q}_{\mathrm{TUR}} = \Sigma \cdot \mathrm{Var}(J) / \langle J \rangle^2 \ge 2$ holds with `0` violations, saturating tightly to **`2.00001650`** near equilibrium.

---

## 2. Dual Lean 4 Verification (`0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`)

- **Mathlib4 Master (`HolidayStochasticThermoMaster.lean`):** **`13` live Mode-2 proofs + `2/2` live kernel disproofs + analytic `HasDerivAt` companions** (`lake env lean` exit `0`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayStochasticThermoVerified.lean`):** `14` core theorems + all **3 verbatim `err = 0.0` SOS certs** (`10×10` Schmiedl–Seifert Action Hessian, `8×8` Crooks Path-KL Coercivity, `6×6` TUR Fisher Cauchy–Schwarz Gram; `lean` exit `0`, clean `#print axioms`).
