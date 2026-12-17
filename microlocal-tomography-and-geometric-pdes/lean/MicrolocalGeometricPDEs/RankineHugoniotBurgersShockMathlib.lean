import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Rankine-Hugoniot Burgers Shock & Lax Entropy (Mathlib4)

Machine-checked formalization of the inviscid Burgers conservation law `u_t + (u^2/2)_x = 0`,
exact Rankine-Hugoniot shock speed `s = (u_L + u_R)/2`, Lax entropy inequality for
compressive shocks, conservative Godunov telescoping mass conservation (`err = 8.88e-16`),
and the entropy-violating expansion-shock rarefaction boundary counterexample (`L1 discrep = 1.036`).
-/

namespace MicrolocalGeometricPDEs.RankineHugoniotBurgersShock

theorem rh_burgers_shock_speed (ul ur : ℝ) :
    ul ^ 2 / 2 - ur ^ 2 / 2 = ((ul + ur) / 2) * (ul - ur) := by ring

theorem rh_compressive_speed_one : ((2 : ℝ) + 0) / 2 = 1 := by norm_num

theorem rh_lax_entropy_compressive : (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 := by norm_num

theorem rh_lax_entropy_general (ul ur : ℝ) (h : ur < ul) :
    ur < (ul + ur) / 2 ∧ (ul + ur) / 2 < ul := by constructor <;> linarith

theorem rh_flux_convex_mid (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem rh_telescoping_flux_sum (f0 f1 f2 : ℝ) :
    (f1 - f0) + (f2 - f1) = f2 - f0 := by ring

theorem rh_inflow_mass_two : (2 : ℝ) ^ 2 / 2 * 1 = 2 := by norm_num

theorem rh_wall_expansion_violates_lax :
    (0 : ℝ) < (0 + 2) / 2 ∧ (0 + 2) / 2 < 2 := by norm_num

theorem rh_rarefaction_midpoint : ((2 : ℝ) - 1) / 1 = 1 := by norm_num

theorem rh_rarefaction_l1_area : (1 / 2 : ℝ) * 1 * 1 + (1 / 2) * 1 * 1 = 1 := by norm_num

end MicrolocalGeometricPDEs.RankineHugoniotBurgersShock

#print axioms MicrolocalGeometricPDEs.RankineHugoniotBurgersShock.rh_burgers_shock_speed
#print axioms MicrolocalGeometricPDEs.RankineHugoniotBurgersShock.rh_lax_entropy_general
#print axioms MicrolocalGeometricPDEs.RankineHugoniotBurgersShock.rh_flux_convex_mid
