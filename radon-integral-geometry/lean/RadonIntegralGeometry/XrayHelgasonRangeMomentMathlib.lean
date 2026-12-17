import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.XrayHelgasonRangeMoment

theorem hl_center_radius_sq_025 : (3 / 10 : ℝ) ^ 2 + (-4 / 10) ^ 2 = 1 / 4 := by
  ring

theorem hl_m2_h0_exact_9_8 : (1 : ℝ) + (1 / 4) / 2 = 9 / 8 := by
  ring

theorem hl_m2_h2_pythag_7_24_25 : ((-7 : ℝ) / 200) ^ 2 + (-24 / 200) ^ 2 = (1 / 8) ^ 2 := by
  ring

theorem hl_m2_quad_nonneg (mu : ℝ) : 1 ≤ 1 + mu ^ 2 := by
  nlinarith [sq_nonneg (mu)]

theorem hl_double_angle_coeff : ((3 / 10 : ℝ) ^ 2 - (-4 / 10) ^ 2) / 2 = -7 / 200 := by
  ring

theorem hl_64_angular_views : (2 : ℕ) ^ 6 = 64 := by
  ring

theorem hl_sin_2theta_coeff : (3 / 10 : ℝ) * (-4 / 10) = -3 / 25 := by norm_num

end RadonIntegralGeometry.XrayHelgasonRangeMoment

#print axioms RadonIntegralGeometry.XrayHelgasonRangeMoment.hl_center_radius_sq_025
#print axioms RadonIntegralGeometry.XrayHelgasonRangeMoment.hl_m2_h0_exact_9_8
#print axioms RadonIntegralGeometry.XrayHelgasonRangeMoment.hl_m2_h2_pythag_7_24_25
#print axioms RadonIntegralGeometry.XrayHelgasonRangeMoment.hl_m2_quad_nonneg
#print axioms RadonIntegralGeometry.XrayHelgasonRangeMoment.hl_double_angle_coeff
#print axioms RadonIntegralGeometry.XrayHelgasonRangeMoment.hl_64_angular_views
#print axioms RadonIntegralGeometry.XrayHelgasonRangeMoment.hl_sin_2theta_coeff
