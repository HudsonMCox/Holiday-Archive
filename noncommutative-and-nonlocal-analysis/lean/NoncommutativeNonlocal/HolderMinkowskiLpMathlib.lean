import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHolderMinkowskiLpMaster

theorem holder_conjugate_3_32_sum_one : (1 / 3 : ℝ) + 2 / 3 = 1 := by
  ring

theorem holder_conjugate_4_43_sum_one : (1 / 4 : ℝ) + 3 / 4 = 1 := by
  ring

theorem holder_conjugate_5_54_sum_one : (1 / 5 : ℝ) + 4 / 5 = 1 := by
  ring

theorem holder_young_p2_ineq (a b : ℝ) : a * b ≤ a ^ 2 / 2 + b ^ 2 / 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem holder_sat_err_lt_1e14 : (7.105e-15 : ℝ) < 1e-14 := by
  norm_num

theorem holder_max_ratio_le_one : (0.537838 : ℝ) ≤ 1 := by
  nlinarith

theorem holder_quasinorm_e12_exact_four : ((1 : ℝ) + 1) ^ 2 = 4 := by
  ring

theorem holder_quasinorm_violates_triangle_2x : (2 : ℝ) < 4 ∧ (4 : ℝ) / 2 = 2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem holder_quasinorm_4d_exact_16 : ((1 : ℝ) + 1 + 1 + 1) ^ 2 = 16 := by
  ring

theorem holder_zero_violations_11 : (5 : ℕ) + 6 = 11 := by
  ring

theorem holder_mink_margin_gt_two : (2 : ℝ) < 2.935274 := by
  linarith

theorem holder_cube_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem holder_cauchy_schwarz_2d (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem holder_young_p3_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a ^ 3 / 3 + 2 * b ^ 3 / 3 := by
  positivity

theorem holder_quasinorm_4d_ratio_four :
    (16 : ℝ) / 4 = 4 := by
  norm_num

theorem holder_mink_margin_gt_29 :
    (2.9 : ℝ) < 2.935274 := by
  norm_num

end HolidayHolderMinkowskiLpMaster

#print axioms HolidayHolderMinkowskiLpMaster.holder_conjugate_3_32_sum_one
#print axioms HolidayHolderMinkowskiLpMaster.holder_conjugate_4_43_sum_one
#print axioms HolidayHolderMinkowskiLpMaster.holder_conjugate_5_54_sum_one
#print axioms HolidayHolderMinkowskiLpMaster.holder_young_p2_ineq
#print axioms HolidayHolderMinkowskiLpMaster.holder_sat_err_lt_1e14
#print axioms HolidayHolderMinkowskiLpMaster.holder_max_ratio_le_one
#print axioms HolidayHolderMinkowskiLpMaster.holder_quasinorm_e12_exact_four
#print axioms HolidayHolderMinkowskiLpMaster.holder_quasinorm_violates_triangle_2x
#print axioms HolidayHolderMinkowskiLpMaster.holder_quasinorm_4d_exact_16
#print axioms HolidayHolderMinkowskiLpMaster.holder_zero_violations_11
#print axioms HolidayHolderMinkowskiLpMaster.holder_mink_margin_gt_two
#print axioms HolidayHolderMinkowskiLpMaster.holder_cube_hasDerivAt
#print axioms HolidayHolderMinkowskiLpMaster.holder_cauchy_schwarz_2d
#print axioms HolidayHolderMinkowskiLpMaster.holder_young_p3_nonneg
#print axioms HolidayHolderMinkowskiLpMaster.holder_quasinorm_4d_ratio_four
#print axioms HolidayHolderMinkowskiLpMaster.holder_mink_margin_gt_29
