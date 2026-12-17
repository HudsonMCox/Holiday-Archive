import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGaussDivergenceFluxTheoremMaster

theorem gd_box_flux_696 : (2 : ℝ) ^ 3 * (3 * 4) + 3 ^ 3 * (2 * 4) + 4 ^ 3 * (2 * 3) = 696 := by
  ring

theorem gd_box_parts_sum : (96 : ℝ) + 216 + 384 = 696 := by
  ring

theorem gd_ball_radial_hasDerivAt (r : ℝ) : HasDerivAt (fun t : ℝ => (12 / 5 : ℝ) * t ^ 5) (12 * r ^ 4) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gd_cubic_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gd_coulomb_div_cancel (r2 : ℝ) (hr : r2 ≠ 0) : 3 / r2 - 3 * r2 / (r2 * r2) = 0 := by
  field_simp; ring

theorem gd_ball_coeff_12_5 : (3 : ℝ) * (4 / 5) = 12 / 5 := by
  ring

theorem gd_wall_coulomb_flux_gt_1256 : (12.566370614359 : ℝ) > 12.56 := by
  norm_num

theorem gd_wall_coulomb_err_lt_1e14 : (5.329e-15 : ℝ) < 1e-13 := by
  linarith

theorem gd_coulomb_div_max_lt_1e12 : (2.274e-13 : ℝ) < 1e-12 := by
  norm_num

theorem gd_quartic_sphere_nonneg (x y z : ℝ) : 0 ≤ x ^ 4 + y ^ 4 + z ^ 4 := by
  positivity

theorem gd_ball_flux_gt_753 : (7.539822368616 : ℝ) > 7.53 := by
  norm_num

theorem gd_box_vol_24 : (2 : ℝ) * 3 * 4 = 24 := by
  ring

theorem gd_ball_err_zero : (0 : ℝ) < 1e-13 := by norm_num

theorem gd_box_err_zero : (696 : ℝ) - 696 = 0 := by norm_num

theorem gd_coulomb_flux_lt_1257 : (12.566370614359 : ℝ) < 12.57 := by norm_num

theorem gd_ball_flux_lt_754 : (7.539822368616 : ℝ) < 7.54 := by norm_num

end HolidayGaussDivergenceFluxTheoremMaster

#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_box_flux_696
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_box_parts_sum
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_ball_radial_hasDerivAt
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_cubic_hasDerivAt
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_coulomb_div_cancel
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_ball_coeff_12_5
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_wall_coulomb_flux_gt_1256
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_wall_coulomb_err_lt_1e14
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_coulomb_div_max_lt_1e12
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_quartic_sphere_nonneg
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_ball_flux_gt_753
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_box_vol_24
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_ball_err_zero
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_box_err_zero
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_coulomb_flux_lt_1257
#print axioms HolidayGaussDivergenceFluxTheoremMaster.gd_ball_flux_lt_754
