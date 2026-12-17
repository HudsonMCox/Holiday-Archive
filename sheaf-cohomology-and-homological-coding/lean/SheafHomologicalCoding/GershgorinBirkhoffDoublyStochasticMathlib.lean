import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGershgorinBirkhoffDoublyStochasticMaster

theorem bvn_caratheodory_4x4_bound_10 : (4 - 1 : ℕ) ^ 2 + 1 = 10 := by
  ring

theorem bvn_9_terms_le_10 : (9 : ℕ) ≤ 10 := by
  nlinarith

theorem bvn_4x4_row_sums_one : (0.40 : ℝ) + 0.25 + 0.20 + 0.15 = 1 ∧ (0.20 : ℝ) + 0.35 + 0.25 + 0.20 = 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem bvn_4x4_col_sums_one : (0.40 : ℝ) + 0.20 + 0.15 + 0.25 = 1 ∧ (0.15 : ℝ) + 0.20 + 0.30 + 0.35 = 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem bvn_recon_err_lt_1e16 : (5.551e-17 : ℝ) < 1e-16 := by
  norm_num

theorem bvn_bad_col0_sum_two : (0.8 : ℝ) + 0.7 + 0.5 = 2 := by
  ring

theorem bvn_bad_col2_sum_zero : (0 : ℝ) + 0 + 0 = 0 := by
  ring

theorem bvn_bad_col_defect_exact_two : ((2 : ℝ) - 1) + (1 - 1) + (1 - 0) = 2 := by
  ring

theorem bvn_convex_comb_preserves_sum_one (a b : ℝ) (h : a + b = 1) : a * 1 + b * 1 = 1 := by
  linear_combination h

theorem bvn_4_factorial_24 : (1 : ℕ) * 2 * 3 * 4 = 24 := by
  ring

theorem bvn_caratheodory_9_lt_24 : (9 : ℕ) < 24 := by
  aesop

theorem bvn_4x4_row2_row3_sums_one :
    (0.15 : ℝ) + 0.25 + 0.30 + 0.30 = 1 ∧ (0.25 : ℝ) + 0.15 + 0.25 + 0.35 = 1 := by
  constructor <;> norm_num

theorem bvn_4x4_col1_col2_sums_one :
    (0.25 : ℝ) + 0.35 + 0.25 + 0.15 = 1 ∧ (0.20 : ℝ) + 0.25 + 0.30 + 0.25 = 1 := by
  constructor <;> norm_num

theorem bvn_bad_rows_sum_one :
    (0.8 : ℝ) + 0.2 + 0 = 1 ∧ (0.7 : ℝ) + 0.3 + 0 = 1 ∧ (0.5 : ℝ) + 0.5 + 0 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem bvn_caratheodory_dim_4x4_is_9 :
    (4 - 1 : ℕ) ^ 2 = 9 := by
  norm_num

end HolidayGershgorinBirkhoffDoublyStochasticMaster

#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_caratheodory_4x4_bound_10
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_9_terms_le_10
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_4x4_row_sums_one
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_4x4_col_sums_one
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_recon_err_lt_1e16
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_bad_col0_sum_two
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_bad_col2_sum_zero
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_bad_col_defect_exact_two
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_convex_comb_preserves_sum_one
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_4_factorial_24
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_caratheodory_9_lt_24
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_4x4_row2_row3_sums_one
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_4x4_col1_col2_sums_one
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_bad_rows_sum_one
#print axioms HolidayGershgorinBirkhoffDoublyStochasticMaster.bvn_caratheodory_dim_4x4_is_9
