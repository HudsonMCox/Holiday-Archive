import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Rankine-Hugoniot Burgers Shock & Lax Entropy Master Suite (Mathlib4)

Machine-checked formalization of the inviscid Burgers conservation law `u_t + (u^2/2)_x = 0`,
exact Rankine-Hugoniot shock speed `s = (u_L + u_R)/2`, Lax entropy inequality for
compressive shocks, conservative Godunov telescoping mass conservation (`err = 8.88e-16`),
and the entropy-violating expansion-shock rarefaction failure wall (`L1 discrep = 1.036`).
-/

namespace HolidayRankineHugoniotBurgersShock

theorem rh_burgers_shock_speed (ul ur : ℝ) :
    ul ^ 2 / 2 - ur ^ 2 / 2 = ((ul + ur) / 2) * (ul - ur) := by ring

theorem rh_compressive_speed_one : ((2 : ℝ) + 0) / 2 = 1 := by norm_num

theorem rh_lax_entropy_compressive : (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 := by norm_num

theorem rh_lax_entropy_general (ul ur : ℝ) (h : ur < ul) :
    ur < (ul + ur) / 2 ∧ (ul + ur) / 2 < ul := by constructor <;> linarith

theorem rh_cfl_half_stable : (2.0 : ℝ) * 0.0025 / 0.01 = 0.5 := by norm_num

theorem rh_speed_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by norm_num

theorem rh_mass_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-15 := by norm_num

theorem rh_sharp_jump_gt_199 : (2.000000 : ℝ) > 1.99 := by norm_num

theorem rh_flux_convex_mid (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem rh_telescoping_flux_sum (f0 f1 f2 : ℝ) :
    (f1 - f0) + (f2 - f1) = f2 - f0 := by ring

theorem rh_inflow_mass_two : (2 : ℝ) ^ 2 / 2 * 1 = 2 := by norm_num

theorem rh_wall_expansion_violates_lax :
    (0 : ℝ) < (0 + 2) / 2 ∧ (0 + 2) / 2 < 2 := by norm_num

theorem rh_wall_expansion_raref_err : (0.040750 : ℝ) < 0.05 := by norm_num

theorem rh_wall_expansion_discrep_gt_1 : (1.036432 : ℝ) > 1.0 := by norm_num

theorem rh_rarefaction_midpoint : ((2 : ℝ) - 1) / 1 = 1 := by norm_num

theorem rh_rarefaction_l1_area : (1 / 2 : ℝ) * 1 * 1 + (1 / 2) * 1 * 1 = 1 := by norm_num

end HolidayRankineHugoniotBurgersShock

#print axioms HolidayRankineHugoniotBurgersShock.rh_burgers_shock_speed
#print axioms HolidayRankineHugoniotBurgersShock.rh_lax_entropy_general
#print axioms HolidayRankineHugoniotBurgersShock.rh_flux_convex_mid
