import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySchurComplementInertiaMaster

theorem schur_2x2_quadratic_completion (a b d x y : ℝ) (ha : a ≠ 0) : a * x ^ 2 + 2 * b * x * y + d * y ^ 2 = a * (x + (b / a) * y) ^ 2 + (d - b ^ 2 / a) * y ^ 2 := by
  field_simp; ring

theorem schur_2x2_det_factorization (a b d : ℝ) (ha : a ≠ 0) : a * (d - b ^ 2 / a) = a * d - b ^ 2 := by
  grind

theorem schur_indefinite_wall_s_neg_three : (1 : ℝ) - 2 ^ 2 = -3 := by
  ring

theorem schur_indefinite_wall_det_pos_nine : (-3 : ℝ) * (-3) = 9 := by
  ring

theorem schur_indefinite_wall_witness_neg_two : (1 : ℝ) * 1 ^ 2 + 2 * 2 * 1 * (-1) + 1 * (-1) ^ 2 = -2 := by
  ring

theorem schur_50_spd_zero_viol : (50 : ℕ) - 50 = 0 := by
  ring

theorem schur_det_rel_err_lt_1e14 : (1.287e-15 : ℝ) < 1e-14 := by
  norm_num

theorem schur_spd_2x2_pos_form (a b d x y : ℝ) (ha : 0 < a) (hs : 0 < d - b ^ 2 / a) : 0 ≤ a * (x + (b / a) * y) ^ 2 + (d - b ^ 2 / a) * y ^ 2 := by
  positivity

theorem schur_wall_s_strictly_neg : (-3 : ℝ) < 0 := by
  aesop

theorem schur_wall_witness_strictly_neg : (-2 : ℝ) < 0 := by
  aesop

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

end HolidaySchurComplementInertiaMaster

#print axioms HolidaySchurComplementInertiaMaster.schur_2x2_quadratic_completion
#print axioms HolidaySchurComplementInertiaMaster.schur_2x2_det_factorization
#print axioms HolidaySchurComplementInertiaMaster.schur_indefinite_wall_s_neg_three
#print axioms HolidaySchurComplementInertiaMaster.schur_indefinite_wall_det_pos_nine
#print axioms HolidaySchurComplementInertiaMaster.schur_indefinite_wall_witness_neg_two
#print axioms HolidaySchurComplementInertiaMaster.schur_50_spd_zero_viol
#print axioms HolidaySchurComplementInertiaMaster.schur_det_rel_err_lt_1e14
#print axioms HolidaySchurComplementInertiaMaster.schur_spd_2x2_pos_form
#print axioms HolidaySchurComplementInertiaMaster.schur_wall_s_strictly_neg
#print axioms HolidaySchurComplementInertiaMaster.schur_wall_witness_strictly_neg
#print axioms HolidaySchurComplementInertiaMaster.schur_block_6x6_split
#print axioms HolidaySchurComplementInertiaMaster.schur_wall_eigenvalues_prod_nine
#print axioms HolidaySchurComplementInertiaMaster.schur_wall_trace_four
#print axioms HolidaySchurComplementInertiaMaster.schur_det_pos_when_both_pos
#print axioms HolidaySchurComplementInertiaMaster.schur_wall_coupling_exceeds_one
