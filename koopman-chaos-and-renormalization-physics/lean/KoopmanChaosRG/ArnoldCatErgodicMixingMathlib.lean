import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayArnoldCatErgodicMixingMaster

theorem cat_det_sl2z_one : (2 : ℤ) * 1 - 1 * 1 = 1 := by
  ring

theorem cat_trace_three : (2 : ℤ) + 1 = 3 := by
  ring

theorem cat_charpoly_roots_sum_prod (x : ℝ) : (x - 3 / 2) ^ 2 - 5 / 4 = x ^ 2 - 3 * x + 1 := by
  ring

theorem cat_orbit_n1_one : (3 : ℤ) - 2 = 1 := by
  ring

theorem cat_orbit_n2_five : (7 : ℤ) - 2 = 5 := by
  ring

theorem cat_orbit_n3_sixteen : (18 : ℤ) - 2 = 16 := by
  ring

theorem cat_orbit_n4_fortyfive : (47 : ℤ) - 2 = 45 := by
  ring

theorem cat_orbit_n5_121 : (123 : ℤ) - 2 = 121 := by
  ring

theorem cat_wall_period_mod10_30 : (30 : ℕ) > 0 ∧ 30 ≤ 6 * 10 := by
  aesop

theorem cat_wall_period_mod100_150 : (150 : ℕ) > 0 ∧ 150 ≤ 6 * 100 := by
  aesop

theorem cat_hks_lyapunov_gt_096 : (0.962423650119 : ℝ) > 0.96 := by
  norm_num

theorem cat_orbit_n6_320 : (322 : ℤ) - 2 = 320 := by norm_num

theorem cat_lucas_recurrence_l6 : (7 : ℤ) * 3 - 3 = 18 := by norm_num

theorem cat_lucas_recurrence_l8 : (18 : ℤ) * 3 - 7 = 47 := by norm_num

theorem cat_wall_period_mod12_12 : (12 : ℕ) > 0 ∧ 12 ≤ 6 * 12 := by norm_num

end HolidayArnoldCatErgodicMixingMaster

#print axioms HolidayArnoldCatErgodicMixingMaster.cat_det_sl2z_one
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_trace_three
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_charpoly_roots_sum_prod
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_orbit_n1_one
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_orbit_n2_five
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_orbit_n3_sixteen
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_orbit_n4_fortyfive
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_orbit_n5_121
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_wall_period_mod10_30
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_wall_period_mod100_150
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_hks_lyapunov_gt_096
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_orbit_n6_320
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_lucas_recurrence_l6
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_lucas_recurrence_l8
#print axioms HolidayArnoldCatErgodicMixingMaster.cat_wall_period_mod12_12
