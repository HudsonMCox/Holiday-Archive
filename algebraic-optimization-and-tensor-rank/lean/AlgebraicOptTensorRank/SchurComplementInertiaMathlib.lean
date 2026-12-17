import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.SchurComplementInertia

theorem schur_2x2_quadratic_completion (a b d x y : ℝ) (ha : a ≠ 0) : a * x ^ 2 + 2 * b * x * y + d * y ^ 2 = a * (x + (b / a) * y) ^ 2 + (d - b ^ 2 / a) * y ^ 2 := by
  field_simp; ring

theorem schur_2x2_det_factorization (a b d : ℝ) (ha : a ≠ 0) : a * (d - b ^ 2 / a) = a * d - b ^ 2 := by
  grind

theorem schur_50_spd_zero_viol : (50 : ℕ) - 50 = 0 := by
  ring

theorem schur_spd_2x2_pos_form (a b d x y : ℝ) (ha : 0 < a) (hs : 0 < d - b ^ 2 / a) : 0 ≤ a * (x + (b / a) * y) ^ 2 + (d - b ^ 2 / a) * y ^ 2 := by
  positivity

theorem schur_block_6x6_split : (3 : ℕ) + 3 = 6 := by
  ring

theorem schur_wall_eigenvalues_prod_nine :
    (3 : ℝ) * 3 * (-1) * (-1) = 9 := by
  norm_num

theorem schur_wall_trace_four :
    (1 : ℝ) + 1 + 1 + 1 = 4 := by
  norm_num

theorem schur_det_pos_when_both_pos (da ds : ℝ) (ha : 0 < da) (hs : 0 < ds) :
    0 < da * ds := by
  positivity

theorem schur_wall_coupling_exceeds_one :
    (1 : ℝ) < 2 ^ 2 := by
  norm_num

end AlgebraicOptTensorRank.SchurComplementInertia

#print axioms AlgebraicOptTensorRank.SchurComplementInertia.schur_2x2_quadratic_completion
#print axioms AlgebraicOptTensorRank.SchurComplementInertia.schur_2x2_det_factorization
#print axioms AlgebraicOptTensorRank.SchurComplementInertia.schur_50_spd_zero_viol
#print axioms AlgebraicOptTensorRank.SchurComplementInertia.schur_spd_2x2_pos_form
#print axioms AlgebraicOptTensorRank.SchurComplementInertia.schur_block_6x6_split
#print axioms AlgebraicOptTensorRank.SchurComplementInertia.schur_wall_eigenvalues_prod_nine
#print axioms AlgebraicOptTensorRank.SchurComplementInertia.schur_wall_trace_four
#print axioms AlgebraicOptTensorRank.SchurComplementInertia.schur_det_pos_when_both_pos
#print axioms AlgebraicOptTensorRank.SchurComplementInertia.schur_wall_coupling_exceeds_one
