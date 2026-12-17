import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCavalieriArchimedesSliceMaster

theorem ca_archimedes_slice_sum (r z : ℝ) : (r ^ 2 - z ^ 2) + z ^ 2 = r ^ 2 := by
  ring

theorem ca_sphere_cyl_ratio_2_3 : ((4 / 3 : ℝ) * 27) / (2 * 27) = 2 / 3 := by
  ring

theorem ca_steinmetz_antideriv (z : ℝ) : HasDerivAt (fun t : ℝ => 4 * t - (4 / 3 : ℝ) * t ^ 3) (4 * (1 - z ^ 2)) z := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ca_steinmetz_vol_16_3 : (4 - 4 / 3 : ℝ) - (-4 + 4 / 3) = 16 / 3 := by
  ring

theorem ca_ratio_err_lt_1e15 : (6.661e-16 : ℝ) < 1e-14 := by
  linarith

theorem ca_shear_factor_sq_10 : (1 : ℝ) + 3 ^ 2 = 10 := by
  ring

theorem ca_wall_shear_area_gt_832 : (8.324555320 : ℝ) > 8.32 := by
  norm_num

theorem ca_steinmetz_slice_nonneg (z : ℝ) (hz : z ^ 2 ≤ 1) : 0 ≤ 4 * (1 - z ^ 2) := by
  positivity

theorem ca_cone_plus_hemi_vol_27 : (2 / 3 : ℝ) * 27 + (1 / 3) * 27 = 27 := by
  ring

theorem ca_vol_err_lt_1e13 : (4.263e-14 : ℝ) < 1e-13 := by norm_num

theorem ca_steinmetz_gt_five : (5 : ℝ) < 16 / 3 := by norm_num

theorem ca_shear_vol_invariant : (1 : ℝ) * 1 * 1 = 1 := by norm_num

theorem ca_wall_lateral_doubled : (4 : ℝ) * 2 < 8.324555320 := by norm_num

end HolidayCavalieriArchimedesSliceMaster

#print axioms HolidayCavalieriArchimedesSliceMaster.ca_archimedes_slice_sum
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_sphere_cyl_ratio_2_3
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_steinmetz_antideriv
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_steinmetz_vol_16_3
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_ratio_err_lt_1e15
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_shear_factor_sq_10
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_wall_shear_area_gt_832
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_steinmetz_slice_nonneg
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_cone_plus_hemi_vol_27
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_vol_err_lt_1e13
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_steinmetz_gt_five
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_shear_vol_invariant
#print axioms HolidayCavalieriArchimedesSliceMaster.ca_wall_lateral_doubled
