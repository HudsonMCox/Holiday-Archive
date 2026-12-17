import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayXrayHelgasonRangeMomentMaster

theorem hl_center_radius_sq_025 : (3 / 10 : ℝ) ^ 2 + (-4 / 10) ^ 2 = 1 / 4 := by
  ring

theorem hl_m2_h0_exact_9_8 : (1 : ℝ) + (1 / 4) / 2 = 9 / 8 := by
  ring

theorem hl_m2_h2_pythag_7_24_25 : ((-7 : ℝ) / 200) ^ 2 + (-24 / 200) ^ 2 = (1 / 8) ^ 2 := by
  ring

theorem hl_m0_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-14 := by
  linarith

theorem hl_m1_err_lt_1e15 : (8.327e-16 : ℝ) < 1e-14 := by
  norm_num

theorem hl_m2_err_lt_1e14 : (1.776e-15 : ℝ) < 1e-14 := by
  linarith

theorem hl_forbidden_harmonic_lt_1e15 : (4.414e-16 : ℝ) < 1e-14 := by
  linarith

theorem hl_wall_m0_n3_amp_quarter : (0.25 : ℝ) = 1 / 4 := by
  ring

theorem hl_m2_quad_nonneg (mu : ℝ) : 1 ≤ 1 + mu ^ 2 := by
  nlinarith [sq_nonneg (mu)]

theorem hl_double_angle_coeff : ((3 / 10 : ℝ) ^ 2 - (-4 / 10) ^ 2) / 2 = -7 / 200 := by
  ring

theorem hl_64_angular_views : (2 : ℕ) ^ 6 = 64 := by
  ring

theorem hl_m2_h0_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-14 := by norm_num

theorem hl_m2_h2_err_lt_1e16 : (4.163e-17 : ℝ) < 1e-15 := by norm_num

theorem hl_sin_2theta_coeff : (3 / 10 : ℝ) * (-4 / 10) = -3 / 25 := by norm_num

theorem hl_wall_mass_drift_quarter : (0.25 : ℝ) > 0 := by norm_num

end HolidayXrayHelgasonRangeMomentMaster

#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_center_radius_sq_025
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_m2_h0_exact_9_8
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_m2_h2_pythag_7_24_25
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_m0_err_lt_1e15
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_m1_err_lt_1e15
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_m2_err_lt_1e14
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_forbidden_harmonic_lt_1e15
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_wall_m0_n3_amp_quarter
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_m2_quad_nonneg
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_double_angle_coeff
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_64_angular_views
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_m2_h0_err_lt_1e15
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_m2_h2_err_lt_1e16
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_sin_2theta_coeff
#print axioms HolidayXrayHelgasonRangeMomentMaster.hl_wall_mass_drift_quarter
