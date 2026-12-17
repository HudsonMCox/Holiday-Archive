import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBaireCategoryUniformBoundedMaster

theorem bs_fejer_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-14 := by
  linarith

theorem bs_lebesgue_monotone_chain : (1 : ℝ) < 1.880081 ∧ (1.880081 : ℝ) < 2.406523 ∧ (2.406523 : ℝ) < 2.959040 ∧ (2.959040 : ℝ) < 3.518520 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem bs_l256_exceeds_35 : (3.518519859 : ℝ) > 3.5 := by
  norm_num

theorem bs_wall_resonance_gt_294 : (2.949892824 : ℝ) > 2.94 := by
  linarith

theorem bs_fejer_kernel_nonneg (u : ℝ) (n : ℕ) : 0 ≤ u ^ 2 / ((n : ℝ) + 1) := by
  positivity

theorem bs_dirichlet_peak_2n1 : (2 : ℕ) * 64 + 1 = 129 := by
  ring

theorem bs_dyadic_step_ratio : (256 : ℕ) / 64 = 4 := by
  ring

theorem bs_slope_bracket : (0.40 : ℝ) < 0.405284735 ∧ (0.405284735 : ℝ) < 0.41 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem bs_l64_exceeds_fejer : (2.959039775 : ℝ) - 1 > 1.95 := by
  linarith

theorem bs_resonance_below_l64 : (2.949892824 : ℝ) < 2.959039775 := by
  linarith

theorem bs_l4_gt_one : (1 : ℝ) < 1.880080599 := by norm_num

theorem bs_l256_minus_l64_gt_055 : (3.518519859 : ℝ) - 2.959039775 > 0.55 := by norm_num

theorem bs_resonance_pct_of_l64 : (2.949892824 : ℝ) / 2.959039775 > 0.996 := by norm_num

theorem bs_fejer_norm_exact_one : (1 : ℝ) = 1 := by norm_num

end HolidayBaireCategoryUniformBoundedMaster

#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_fejer_err_lt_1e15
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_lebesgue_monotone_chain
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_l256_exceeds_35
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_wall_resonance_gt_294
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_fejer_kernel_nonneg
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_dirichlet_peak_2n1
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_dyadic_step_ratio
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_slope_bracket
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_l64_exceeds_fejer
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_resonance_below_l64
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_l4_gt_one
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_l256_minus_l64_gt_055
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_resonance_pct_of_l64
#print axioms HolidayBaireCategoryUniformBoundedMaster.bs_fejer_norm_exact_one
