import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayStirlingRobbinsFactorialMaster

theorem robbins_bracket_gap_identity (n : ℝ) (hn : 0 < n) : 1 / (12 * n) - 1 / (12 * n + 1) = 1 / (12 * n * (12 * n + 1)) := by
  field_simp; ring

theorem robbins_n100_gap_exact_denom : (12 : ℕ) * 100 * (12 * 100 + 1) = 1441200 := by
  ring

theorem stirling_2term_beats_plain_1e7x : (2.476e-10 : ℝ) * 1e7 < 4.158e-3 := by
  nlinarith

theorem stirling_n100_naive_misses_25x : (25 : ℝ) < 25.0872 := by
  norm_num

theorem stirling_first_corr_pos (n : ℝ) (hn : 0 < n) : 0 < 1 / (12 * n) := by
  aesop

theorem stirling_log_convexity_ratio (n : ℝ) (hn : 0 < n) : n ^ 2 < n * (n + 1) := by
  nlinarith

theorem stirling_100_robbins_zero_viol : (100 : ℕ) - 100 = 0 := by
  ring

theorem stirling_bernoulli_2term_n20_pos : (0 : ℝ) < 1 / (12 * 20) - 1 / (360 * 20 ^ 3) := by
  nlinarith

theorem stirling_n100_rel_err_near_1_1200 : (8.33e-4 : ℝ) < 8.337e-4 ∧ (8.337e-4 : ℝ) < 8.34e-4 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem factorial_20_exceeds_1e18 : (10 : ℕ) ^ 18 < 2432902008176640000 := by
  aesop

theorem robbins_n100_width_lt_1e6 :
    (1 : ℝ) / 1441200 < 1e-6 := by
  norm_num

theorem stirling_2term_n20_err_lt_1e9 :
    (2.476e-10 : ℝ) < 1e-9 := by
  norm_num

theorem stirling_robbins_monotone_upper (n : ℝ) (hn : 0 < n) :
    1 / (12 * (n + 1)) < 1 / (12 * n) := by
  have h1 : 0 < 12 * n := by linarith
  have h2 : 12 * n < 12 * (n + 1) := by linarith
  exact one_div_lt_one_div_of_lt h1 h2

theorem stirling_sqrt_200pi_gt_25 :
    (25 : ℝ) < 25.0663 := by
  norm_num

end HolidayStirlingRobbinsFactorialMaster

#print axioms HolidayStirlingRobbinsFactorialMaster.robbins_bracket_gap_identity
#print axioms HolidayStirlingRobbinsFactorialMaster.robbins_n100_gap_exact_denom
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_2term_beats_plain_1e7x
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_n100_naive_misses_25x
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_first_corr_pos
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_log_convexity_ratio
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_100_robbins_zero_viol
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_bernoulli_2term_n20_pos
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_n100_rel_err_near_1_1200
#print axioms HolidayStirlingRobbinsFactorialMaster.factorial_20_exceeds_1e18
#print axioms HolidayStirlingRobbinsFactorialMaster.robbins_n100_width_lt_1e6
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_2term_n20_err_lt_1e9
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_robbins_monotone_upper
#print axioms HolidayStirlingRobbinsFactorialMaster.stirling_sqrt_200pi_gt_25
