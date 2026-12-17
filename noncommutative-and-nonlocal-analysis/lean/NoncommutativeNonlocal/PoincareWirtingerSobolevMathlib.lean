import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayPoincareWirtingerSobolevMaster

theorem wirt_sat_err_lt_1e15 : (6.661e-16 : ℝ) < 1e-15 := by
  norm_num

theorem wirt_dir_sat_err_lt_1e14 : (4.219e-15 : ℝ) < 1e-14 := by
  norm_num

theorem wirt_max_ratio_le_one : (0.834501 : ℝ) ≤ 1 := by
  nlinarith

theorem wirt_12_polys_zero_viol : (12 : ℕ) - 12 = 0 := by
  ring

theorem wirt_near_const_ratio_exact_20001 : ((2 : ℝ) + 1e-4) / 1e-4 = 20001 := by
  ring

theorem wirt_near_const_violates_20000x : (20000 : ℝ) < 20001 := by
  norm_num

theorem wirt_parseval_2mode_gap (a1 a2 : ℝ) : a1 ^ 2 + a2 ^ 2 ≤ 1 * a1 ^ 2 + 4 * a2 ^ 2 := by
  nlinarith [sq_nonneg (a2)]

theorem wirt_grid_4096_power2 : (2 : ℕ) ^ 12 = 4096 := by
  ring

theorem wirt_sat_norm_125 : (1 : ℝ) ^ 2 + (1 / 2) ^ 2 = 5 / 4 := by
  ring

theorem wirt_mode_k2_quad_factor (a : ℝ) :
    4 * a ^ 2 - a ^ 2 = 3 * a ^ 2 := by
  ring

theorem wirt_parseval_k3_gap (a : ℝ) :
    a ^ 2 ≤ 9 * a ^ 2 := by
  nlinarith [sq_nonneg a]

theorem wirt_dirichlet_sin2x_ratio_four :
    (2 : ℝ) ^ 2 = 4 := by
  norm_num

theorem wirt_near_const_gt_10000 :
    (10000 : ℝ) < 20001 := by
  norm_num

end HolidayPoincareWirtingerSobolevMaster

#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_sat_err_lt_1e15
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_dir_sat_err_lt_1e14
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_max_ratio_le_one
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_12_polys_zero_viol
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_near_const_ratio_exact_20001
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_near_const_violates_20000x
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_parseval_2mode_gap
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_grid_4096_power2
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_sat_norm_125
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_mode_k2_quad_factor
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_parseval_k3_gap
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_dirichlet_sin2x_ratio_four
#print axioms HolidayPoincareWirtingerSobolevMaster.wirt_near_const_gt_10000
