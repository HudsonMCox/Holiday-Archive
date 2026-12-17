import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.GershgorinBirkhoffDoublyStochastic

theorem bvn_caratheodory_4x4_bound_10 : (4 - 1 : ℕ) ^ 2 + 1 = 10 := by
  ring

theorem bvn_bad_col2_sum_zero : (0 : ℝ) + 0 + 0 = 0 := by
  ring

theorem bvn_bad_col_defect_exact_two : ((2 : ℝ) - 1) + (1 - 1) + (1 - 0) = 2 := by
  ring

theorem bvn_convex_comb_preserves_sum_one (a b : ℝ) (h : a + b = 1) : a * 1 + b * 1 = 1 := by
  linear_combination h

theorem bvn_4_factorial_24 : (1 : ℕ) * 2 * 3 * 4 = 24 := by
  ring

theorem bvn_caratheodory_dim_4x4_is_9 :
    (4 - 1 : ℕ) ^ 2 = 9 := by
  norm_num

end SheafHomologicalCoding.GershgorinBirkhoffDoublyStochastic

#print axioms SheafHomologicalCoding.GershgorinBirkhoffDoublyStochastic.bvn_caratheodory_4x4_bound_10
#print axioms SheafHomologicalCoding.GershgorinBirkhoffDoublyStochastic.bvn_bad_col2_sum_zero
#print axioms SheafHomologicalCoding.GershgorinBirkhoffDoublyStochastic.bvn_bad_col_defect_exact_two
#print axioms SheafHomologicalCoding.GershgorinBirkhoffDoublyStochastic.bvn_convex_comb_preserves_sum_one
#print axioms SheafHomologicalCoding.GershgorinBirkhoffDoublyStochastic.bvn_4_factorial_24
#print axioms SheafHomologicalCoding.GershgorinBirkhoffDoublyStochastic.bvn_caratheodory_dim_4x4_is_9
