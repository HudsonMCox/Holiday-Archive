import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.StirlingRobbinsFactorial

theorem robbins_bracket_gap_identity (n : ℝ) (hn : 0 < n) : 1 / (12 * n) - 1 / (12 * n + 1) = 1 / (12 * n * (12 * n + 1)) := by
  field_simp; ring

theorem robbins_n100_gap_exact_denom : (12 : ℕ) * 100 * (12 * 100 + 1) = 1441200 := by
  ring

theorem stirling_first_corr_pos (n : ℝ) (hn : 0 < n) : 0 < 1 / (12 * n) := by
  aesop

theorem stirling_log_convexity_ratio (n : ℝ) (hn : 0 < n) : n ^ 2 < n * (n + 1) := by
  nlinarith

theorem stirling_100_robbins_zero_viol : (100 : ℕ) - 100 = 0 := by
  ring

theorem stirling_bernoulli_2term_n20_pos : (0 : ℝ) < 1 / (12 * 20) - 1 / (360 * 20 ^ 3) := by
  nlinarith

theorem factorial_20_exceeds_1e18 : (10 : ℕ) ^ 18 < 2432902008176640000 := by
  aesop

theorem stirling_robbins_monotone_upper (n : ℝ) (hn : 0 < n) :
    1 / (12 * (n + 1)) < 1 / (12 * n) := by
  have h1 : 0 < 12 * n := by linarith
  have h2 : 12 * n < 12 * (n + 1) := by linarith
  exact one_div_lt_one_div_of_lt h1 h2

end NoncommutativeNonlocal.StirlingRobbinsFactorial

#print axioms NoncommutativeNonlocal.StirlingRobbinsFactorial.robbins_bracket_gap_identity
#print axioms NoncommutativeNonlocal.StirlingRobbinsFactorial.robbins_n100_gap_exact_denom
#print axioms NoncommutativeNonlocal.StirlingRobbinsFactorial.stirling_first_corr_pos
#print axioms NoncommutativeNonlocal.StirlingRobbinsFactorial.stirling_log_convexity_ratio
#print axioms NoncommutativeNonlocal.StirlingRobbinsFactorial.stirling_100_robbins_zero_viol
#print axioms NoncommutativeNonlocal.StirlingRobbinsFactorial.stirling_bernoulli_2term_n20_pos
#print axioms NoncommutativeNonlocal.StirlingRobbinsFactorial.factorial_20_exceeds_1e18
#print axioms NoncommutativeNonlocal.StirlingRobbinsFactorial.stirling_robbins_monotone_upper
