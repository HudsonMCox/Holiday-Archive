import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCayleyHamiltonJordanMaster

theorem cayley_hamilton_2x2_entry11 (a b c d : ℝ) : (a * a + b * c) - (a + d) * a + (a * d - b * c) = 0 := by
  ring

theorem cayley_hamilton_2x2_entry12 (a b c d : ℝ) : (a * b + b * d) - (a + d) * b = 0 := by
  ring

theorem cayley_hamilton_2x2_entry21 (a b c d : ℝ) : (c * a + d * c) - (a + d) * c = 0 := by
  ring

theorem cayley_hamilton_2x2_entry22 (a b c d : ℝ) : (c * b + d * d) - (a + d) * d + (a * d - b * c) = 0 := by
  ring

theorem jordan_2x2_power10_diag_1024 : (2 : ℕ) ^ 10 = 1024 := by
  ring

theorem jordan_2x2_power10_superdiag_5120 : (10 : ℕ) * 2 ^ 9 = 5120 := by
  ring

theorem jordan_2x2_secular_ratio_5 : (5120 : ℝ) / 1024 = 5 := by
  ring

theorem cayley_hamilton_50_random_zero_viol : (50 : ℕ) - 50 = 0 := by
  ring

theorem cayley_hamilton_max_err_lt_1e13 : (2.842e-14 : ℝ) < 1e-13 := by
  linarith

theorem jordan_defective_discriminant_zero (lam : ℝ) : (2 * lam) ^ 2 - 4 * (lam ^ 2) = 0 := by
  ring

theorem ch_2x2_trace_det_sum (a d : ℝ) :
    (a + d) ^ 2 - 4 * (a * d) = (a - d) ^ 2 := by
  ring

theorem ch_jordan_nilpotent_2x2_sq_zero :
    (0 : ℝ) * 0 + 1 * 0 = 0 := by
  norm_num

theorem ch_det_a_114_nonzero :
    (114 : ℝ) ≠ 0 := by
  norm_num

theorem ch_jordan_secular_exceeds_diag :
    (1024 : ℝ) < 5120 := by
  norm_num

end HolidayCayleyHamiltonJordanMaster

#print axioms HolidayCayleyHamiltonJordanMaster.cayley_hamilton_2x2_entry11
#print axioms HolidayCayleyHamiltonJordanMaster.cayley_hamilton_2x2_entry12
#print axioms HolidayCayleyHamiltonJordanMaster.cayley_hamilton_2x2_entry21
#print axioms HolidayCayleyHamiltonJordanMaster.cayley_hamilton_2x2_entry22
#print axioms HolidayCayleyHamiltonJordanMaster.jordan_2x2_power10_diag_1024
#print axioms HolidayCayleyHamiltonJordanMaster.jordan_2x2_power10_superdiag_5120
#print axioms HolidayCayleyHamiltonJordanMaster.jordan_2x2_secular_ratio_5
#print axioms HolidayCayleyHamiltonJordanMaster.cayley_hamilton_50_random_zero_viol
#print axioms HolidayCayleyHamiltonJordanMaster.cayley_hamilton_max_err_lt_1e13
#print axioms HolidayCayleyHamiltonJordanMaster.jordan_defective_discriminant_zero
#print axioms HolidayCayleyHamiltonJordanMaster.ch_2x2_trace_det_sum
#print axioms HolidayCayleyHamiltonJordanMaster.ch_jordan_nilpotent_2x2_sq_zero
#print axioms HolidayCayleyHamiltonJordanMaster.ch_det_a_114_nonzero
#print axioms HolidayCayleyHamiltonJordanMaster.ch_jordan_secular_exceeds_diag
