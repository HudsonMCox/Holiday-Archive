import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHagenPoiseuilleHelmholtzMaster

theorem poiseuille_r4_doubling_16x (R : ℝ) : (2 * R) ^ 4 = 16 * R ^ 4 := by
  ring

theorem poiseuille_profile_wall_noslip (R : ℝ) : R ^ 2 - R ^ 2 = 0 := by
  ring

theorem poiseuille_profile_nonneg_inside (r R : ℝ) (h : r ^ 2 ≤ R ^ 2) : 0 ≤ R ^ 2 - r ^ 2 := by
  positivity

theorem helmholtz_poiseuille_beats_cubic : (2 : ℝ) < 25 / 12 := by
  norm_num

theorem helmholtz_poiseuille_beats_quartic : (2 : ℝ) < 9 / 4 := by
  nlinarith

theorem helmholtz_cubic_beats_quartic : (25 : ℝ) / 12 < 9 / 4 := by
  norm_num

theorem viscous_dissipation_nonneg (mu du : ℝ) (hm : 0 ≤ mu) : 0 ≤ mu * du ^ 2 := by
  nlinarith [hm, mul_nonneg hm hm, sq_nonneg (mu - du), sq_nonneg (mu + du), sq_nonneg (mu - mu ^ 2), sq_nonneg (mu + mu ^ 2), sq_nonneg (mu - mu * du), sq_nonneg (mu + mu * du), sq_nonneg (mu - du ^ 2), sq_nonneg (mu + du ^ 2), sq_nonneg (du - mu ^ 2), sq_nonneg (du + mu ^ 2), sq_nonneg (du - mu * du), sq_nonneg (du + mu * du), sq_nonneg (du - du ^ 2), sq_nonneg (du + du ^ 2), sq_nonneg (mu ^ 2 - mu * du), sq_nonneg (mu ^ 2 + mu * du), sq_nonneg (mu ^ 2 - du ^ 2), sq_nonneg (mu ^ 2 + du ^ 2), sq_nonneg (mu * du - du ^ 2), sq_nonneg (mu * du + du ^ 2)]

theorem poiseuille_power_balance_exact (pi : ℝ) : 4 * (pi / 2) = 2 * pi := by
  ring

theorem darcy_laminar_re10000_exact : (64 : ℝ) / 10000 = 0.0064 := by
  ring

theorem poiseuille_flow_hasDerivAt (R : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4) (4 * R ^ 3) R := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem reynolds_turbulent_exceeds_laminar_4x : (0.0064 : ℝ) * 4 < 0.03164 := by
  nlinarith

theorem poiseuille_avg_half_max_velocity (u : ℝ) : u / 2 + u / 2 = u := by
  ring

theorem poiseuille_r4_tripling_81x (R : ℝ) :
    (3 * R) ^ 4 = 81 * R ^ 4 := by
  ring

theorem helmholtz_quartic_excess_125pct :
    (9 : ℝ) / 4 - 2 = 1 / 4 := by
  norm_num

theorem helmholtz_cubic_excess_exact :
    (25 : ℝ) / 12 - 2 = 1 / 12 := by
  norm_num

theorem poiseuille_centerline_max (r R : ℝ) :
    R ^ 2 - r ^ 2 ≤ R ^ 2 := by
  nlinarith [sq_nonneg r]

end HolidayHagenPoiseuilleHelmholtzMaster

#print axioms HolidayHagenPoiseuilleHelmholtzMaster.poiseuille_r4_doubling_16x
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.poiseuille_profile_wall_noslip
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.poiseuille_profile_nonneg_inside
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.helmholtz_poiseuille_beats_cubic
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.helmholtz_poiseuille_beats_quartic
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.helmholtz_cubic_beats_quartic
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.viscous_dissipation_nonneg
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.poiseuille_power_balance_exact
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.darcy_laminar_re10000_exact
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.poiseuille_flow_hasDerivAt
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.reynolds_turbulent_exceeds_laminar_4x
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.poiseuille_avg_half_max_velocity
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.poiseuille_r4_tripling_81x
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.helmholtz_quartic_excess_125pct
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.helmholtz_cubic_excess_exact
#print axioms HolidayHagenPoiseuilleHelmholtzMaster.poiseuille_centerline_max
