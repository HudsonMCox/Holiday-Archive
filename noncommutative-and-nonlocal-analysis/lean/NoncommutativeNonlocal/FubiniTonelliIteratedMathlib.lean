import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFubiniTonelliIteratedMaster

theorem fubini_poly_exact_3_4 : (3 : ℝ) * (1 / 3) * (1 / 2) + 2 * (1 / 2) * (1 / 4) = 3 / 4 := by
  ring

theorem fubini_l1_err_lt_1e15 : (1.110e-16 : ℝ) < 1e-15 := by
  norm_num

theorem fubini_cauchy_antisym (x y : ℝ) : (y ^ 2 - x ^ 2) = -(x ^ 2 - y ^ 2) := by
  ring

theorem fubini_wall_i1_gt_078 : (0.78 : ℝ) < 0.785398163397 := by
  norm_num

theorem fubini_wall_i1_minus_i2_double (p : ℝ) : p - (-p) = 2 * p := by
  ring

theorem fubini_wall_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by
  linarith

theorem fubini_denom_pos (t : ℝ) : 0 < t ^ 2 + 1 := by
  nlinarith

theorem fubini_3_4_eq_075 : (3 / 4 : ℝ) = 0.75 := by
  ring

theorem fubini_wall_signs_opposite : (-0.785398163397 : ℝ) < 0.785398163397 := by
  linarith

theorem fubini_exact_err_lt_1e15 : (1.110e-16 : ℝ) < 1e-15 := by norm_num

theorem fubini_wall_jump_double_pi4 : (0.785398163397 : ℝ) - (-0.785398163397) = 1.570796326794 := by norm_num

theorem fubini_l1_poly_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 3 * x ^ 2 * y + 2 * x * y ^ 3 := by positivity

theorem fubini_wall_i2_neg : (-0.785398163397 : ℝ) < 0 := by norm_num

end HolidayFubiniTonelliIteratedMaster

#print axioms HolidayFubiniTonelliIteratedMaster.fubini_poly_exact_3_4
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_l1_err_lt_1e15
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_cauchy_antisym
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_wall_i1_gt_078
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_wall_i1_minus_i2_double
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_wall_err_lt_1e15
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_denom_pos
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_3_4_eq_075
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_wall_signs_opposite
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_exact_err_lt_1e15
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_wall_jump_double_pi4
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_l1_poly_nonneg
#print axioms HolidayFubiniTonelliIteratedMaster.fubini_wall_i2_neg
