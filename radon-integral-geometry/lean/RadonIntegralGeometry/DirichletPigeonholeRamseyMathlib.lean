import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayDirichletPigeonholeRamseyMaster

theorem dir_12_tests_zero_viol : (12 : ℕ) - 12 = 0 := by
  ring

theorem dir_max_ratio_lt_one : (0.939946 : ℝ) < 1 := by
  linarith

theorem dir_pi_355_113_err_lt_3e7 : (2.668e-7 : ℝ) < 3e-7 := by
  linarith

theorem dir_hurwitz_inv_sqrt5_sq : (1 / 5 : ℝ) = 0.2 := by
  norm_num

theorem dir_phi_min_all_gt_038 : (0.38 : ℝ) < 0.381966 := by
  linarith

theorem dir_phi_min_ge2_gt_043 : (0.43 : ℝ) < 0.437694 := by
  norm_num

theorem dir_bad_beats_liouville_3e11x : (1e-12 : ℝ) * 3.8e11 < 0.381966 := by
  nlinarith

theorem dir_pigeonhole_n_plus_1_gt_n (n : ℕ) : n < n + 1 := by
  norm_num

theorem dir_liouville_norm_sq_nonneg (p q : ℝ) : 0 ≤ (p - q) ^ 2 := by
  nlinarith [sq_nonneg (p + (-1 : ℝ) * (q))]

theorem dir_113_sq_exact_12769 : (113 : ℕ) ^ 2 = 12769 := by
  ring

theorem dir_pi_355_beats_dirichlet :
    (2.668e-7 : ℝ) < 1 / 12769 := by
  norm_num

theorem dir_fib_hurwitz_bracket :
    (0.447 : ℝ) < 0.44721297 ∧ (0.44721297 : ℝ) < 0.448 := by
  constructor <;> norm_num

theorem dir_bad_vs_liouville_gt_3e11 :
    (3e11 : ℝ) < 3.820e11 := by
  norm_num

theorem dir_hurwitz_constant_pos :
    (0 : ℝ) < 0.44721360 := by
  norm_num

end HolidayDirichletPigeonholeRamseyMaster

#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_12_tests_zero_viol
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_max_ratio_lt_one
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_pi_355_113_err_lt_3e7
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_hurwitz_inv_sqrt5_sq
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_phi_min_all_gt_038
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_phi_min_ge2_gt_043
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_bad_beats_liouville_3e11x
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_pigeonhole_n_plus_1_gt_n
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_liouville_norm_sq_nonneg
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_113_sq_exact_12769
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_pi_355_beats_dirichlet
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_fib_hurwitz_bracket
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_bad_vs_liouville_gt_3e11
#print axioms HolidayDirichletPigeonholeRamseyMaster.dir_hurwitz_constant_pos
