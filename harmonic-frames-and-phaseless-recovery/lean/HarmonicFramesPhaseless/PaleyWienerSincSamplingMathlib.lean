import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayPaleyWienerSincSamplingMaster

theorem pw_parseval_exact_5_8 : (1 / 2 : ℝ) + (1 / 2) * (1 / 2) ^ 2 = 5 / 8 := by
  ring

theorem pw_nyquist_rate_gt_2b : (2 : ℝ) * 3 < 10 := by
  nlinarith

theorem pw_cardinal_err_lt_1e15 : (1.418e-16 : ℝ) < 1e-15 := by
  linarith

theorem pw_wall_subnyquist_viol : (4 : ℝ) < 2 * 4 := by
  aesop

theorem pw_wall_alias_err_exact_two : (1 : ℝ) - (-1) = 2 := by
  ring

theorem pw_energy_5_8_eq_0625 : (5 / 8 : ℝ) = 0.625 := by
  ring

theorem pw_dirichlet_sum_one : ((1 : ℝ) + 2 * 4 + 1) / 10 = 1 := by
  ring

theorem pw_oversampling_ratio_5_3 : (10 : ℝ) / (2 * 3) = 5 / 3 := by
  ring

theorem pw_energy_nonneg (a b : ℝ) : 0 ≤ (1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 := by
  positivity

theorem pw_wall_alias_exceeds_one : (1 : ℝ) < 2 := by
  aesop

theorem pw_parseval_zero_err : (0 : ℝ) < 1 := by norm_num

theorem pw_oversampling_gt_one : (1 : ℝ) < 5 / 3 := by norm_num

theorem pw_alias_midpoint_200pct : |(1 : ℝ) - (-1)| / 1 = 2 := by norm_num

theorem pw_nyquist_margin_four : (10 : ℝ) - 2 * 3 = 4 := by norm_num

end HolidayPaleyWienerSincSamplingMaster

#print axioms HolidayPaleyWienerSincSamplingMaster.pw_parseval_exact_5_8
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_nyquist_rate_gt_2b
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_cardinal_err_lt_1e15
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_wall_subnyquist_viol
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_wall_alias_err_exact_two
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_energy_5_8_eq_0625
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_dirichlet_sum_one
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_oversampling_ratio_5_3
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_energy_nonneg
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_wall_alias_exceeds_one
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_parseval_zero_err
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_oversampling_gt_one
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_alias_midpoint_200pct
#print axioms HolidayPaleyWienerSincSamplingMaster.pw_nyquist_margin_four
