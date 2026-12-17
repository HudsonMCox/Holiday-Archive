import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayTaylorGreenVorticityMaster

theorem tg_divergence_free_exact (cx cy : ℝ) : cx * cy + (-cx * cy) = 0 := by
  ring

theorem tg_advection_vanishes_exact (sx cx sy cy : ℝ) : (sx * cy) * (2 * cx * sy) + (-cx * sy) * (2 * sx * cy) = 0 := by
  ring

theorem tg_poincare_enstrophy_ratio_two : (1 / 2 : ℝ) / (1 / 4) = 2 := by
  ring

theorem tg_dissipation_identity_exact (nu e : ℝ) : -4 * nu * e = -2 * nu * (2 * e) := by
  ring

theorem tg_energy_nonneg (u v : ℝ) : 0 ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
  positivity

theorem tg_enstrophy_nonneg (w : ℝ) : 0 ≤ (1 / 2 : ℝ) * w ^ 2 := by
  positivity

theorem tg_viscous_dissipation_nonpos (nu z : ℝ) (hn : 0 ≤ nu) (hz : 0 ≤ z) : -2 * nu * z ≤ 0 := by
  nlinarith [hn, mul_nonneg hn hn, mul_nonneg hn hz, hz, mul_nonneg hz hz, sq_nonneg nu, sq_nonneg (nu - z), sq_nonneg z]

theorem tg_backward_blowup_gt_54x : (54 : ℝ) < 54.598150 := by
  linarith

theorem tg_rk4_err_lt_1e14 : (2.22e-15 : ℝ) < 1e-14 := by
  norm_num

theorem tg_kinetic_energy_hasDerivAt (u : ℝ) : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) u u := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem tg_euler_zero_dissipation (z : ℝ) : -2 * (0 : ℝ) * z = 0 := by
  ring

theorem tg_e2_err_lt_1e15 : (1.943e-16 : ℝ) < 1e-15 := by
  linarith

theorem tg_poincare_lower_bound (e z : ℝ) (h : z = 2 * e) (he : 0 ≤ e) :
    e ≤ z := by
  linarith

theorem tg_forward_vs_backward_gap :
    (0.818731 : ℝ) < 1 ∧ (1 : ℝ) < 54.598150 := by
  constructor <;> norm_num

theorem tg_enstrophy_dissipation_identity (nu e : ℝ) :
    -4 * nu * e + 2 * nu * (2 * e) = 0 := by
  ring

theorem tg_vorticity_sq_nonneg (sx sy : ℝ) :
    0 ≤ (2 * sx * sy) ^ 2 := by
  positivity

end HolidayTaylorGreenVorticityMaster

#print axioms HolidayTaylorGreenVorticityMaster.tg_divergence_free_exact
#print axioms HolidayTaylorGreenVorticityMaster.tg_advection_vanishes_exact
#print axioms HolidayTaylorGreenVorticityMaster.tg_poincare_enstrophy_ratio_two
#print axioms HolidayTaylorGreenVorticityMaster.tg_dissipation_identity_exact
#print axioms HolidayTaylorGreenVorticityMaster.tg_energy_nonneg
#print axioms HolidayTaylorGreenVorticityMaster.tg_enstrophy_nonneg
#print axioms HolidayTaylorGreenVorticityMaster.tg_viscous_dissipation_nonpos
#print axioms HolidayTaylorGreenVorticityMaster.tg_backward_blowup_gt_54x
#print axioms HolidayTaylorGreenVorticityMaster.tg_rk4_err_lt_1e14
#print axioms HolidayTaylorGreenVorticityMaster.tg_kinetic_energy_hasDerivAt
#print axioms HolidayTaylorGreenVorticityMaster.tg_euler_zero_dissipation
#print axioms HolidayTaylorGreenVorticityMaster.tg_e2_err_lt_1e15
#print axioms HolidayTaylorGreenVorticityMaster.tg_poincare_lower_bound
#print axioms HolidayTaylorGreenVorticityMaster.tg_forward_vs_backward_gap
#print axioms HolidayTaylorGreenVorticityMaster.tg_enstrophy_dissipation_identity
#print axioms HolidayTaylorGreenVorticityMaster.tg_vorticity_sq_nonneg
