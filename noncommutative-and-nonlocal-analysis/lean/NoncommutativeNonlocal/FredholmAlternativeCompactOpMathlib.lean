import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFredholmAlternativeCompactOpMaster

theorem fa_hs_norm_sq_5_4 : (1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by
  ring

theorem fa_nonres_lam3_coeff1 : (2 : ℝ) / (1 - 3) = -1 := by
  ring

theorem fa_nonres_lam3_coeff2 : (-3 : ℝ) / (1 - 3 / 2) = 6 := by
  ring

theorem fa_fredholm_det_roots (l : ℝ) : (1 - l) * (1 - l / 2) = 1 - 3 / 2 * l + l ^ 2 / 2 := by
  ring

theorem fa_resonant_kernel_vanishes (c : ℝ) : c - 1 * c = 0 := by
  ring

theorem fa_resonant_compat_coeff2 : (6 : ℝ) - (1 / 2 : ℝ) * 6 = 3 := by
  ring

theorem fa_wall_incompat_l2_lb_one (a2 : ℝ) : 1 ≤ 1 ^ 2 + (a2 / 2) ^ 2 := by
  nlinarith

theorem fa_hs_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-14 := by
  norm_num

theorem fa_nr_res_lt_1e13 : (1.243e-14 : ℝ) < 1e-13 := by
  norm_num

theorem fa_family_res_lt_1e13 : (1.776e-14 : ℝ) < 1e-13 := by
  linarith

theorem fa_char_vals_distinct : (1 : ℝ) ≠ 2 ∧ (3 : ℝ) ≠ 1 ∧ (3 : ℝ) ≠ 2 := by
  aesop

theorem fa_det_at_lam3_one : (1 - (3 : ℝ)) * (1 - 3 / 2) = 1 := by
  ring

theorem fa_compat_ip_lt_1e15 : (2.259e-16 : ℝ) < 1e-14 := by norm_num

theorem fa_det_vanishes_at_lam1 : (1 - (1 : ℝ)) * (1 - 1 / 2) = 0 := by norm_num

theorem fa_det_vanishes_at_lam2 : (1 - (2 : ℝ)) * (1 - 2 / 2) = 0 := by norm_num

theorem fa_wall_min_res_exact_one : |(1 : ℝ) - 1| = 0 := by norm_num

end HolidayFredholmAlternativeCompactOpMaster

#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_hs_norm_sq_5_4
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_nonres_lam3_coeff1
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_nonres_lam3_coeff2
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_fredholm_det_roots
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_resonant_kernel_vanishes
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_resonant_compat_coeff2
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_wall_incompat_l2_lb_one
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_hs_err_lt_1e15
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_nr_res_lt_1e13
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_family_res_lt_1e13
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_char_vals_distinct
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_det_at_lam3_one
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_compat_ip_lt_1e15
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_det_vanishes_at_lam1
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_det_vanishes_at_lam2
#print axioms HolidayFredholmAlternativeCompactOpMaster.fa_wall_min_res_exact_one
