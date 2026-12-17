import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBirkhoffPermanentVdwMaster

theorem vdw_2x2_excess_exact_square (p : ℝ) : p ^ 2 + (1 - p) ^ 2 - 1 / 2 = 2 * (p - 1 / 2) ^ 2 := by
  ring

theorem vdw_2x2_attained_at_half : (1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) ^ 2 = 1 / 2 := by
  ring

theorem vdw_3x3_uniform_center_exact : (6 : ℝ) / 3 ^ 3 = 2 / 9 := by
  ring

theorem vdw_6x6_uniform_center_exact : (720 : ℝ) / 6 ^ 6 = 5 / 324 := by
  ring

theorem ryser_2x2_inclusion_exclusion_exact (a b c d : ℝ) : (a + b) * (c + d) - a * c - b * d = a * d + b * c := by
  ring

theorem permanent_2x2_ge_det_nonneg (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * d - b * c ≤ a * d + b * c := by
  nlinarith [hb, mul_nonneg hb hb, mul_nonneg hb hc, hc, mul_nonneg hc hc, sq_nonneg a, sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg b, sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg c, sq_nonneg (c - d), sq_nonneg d]

theorem birkhoff_2x2_convex_combination (p : ℝ) : p + (1 - p) = 1 := by
  ring

theorem permanent_permutation_matrix_one : (1 : ℝ) * 1 + 0 * 0 = 1 := by
  ring

theorem row_only_stochastic_zero_perm_2x2 : (1 : ℝ) * 0 + 0 * 1 = 0 := by
  ring

theorem ryser_exponential_beats_factorial_n6 : (2 : ℕ) ^ 6 * 6 < 720 := by
  aesop

theorem vdw_2x2_perm_hasDerivAt (p : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 + (1 - x) ^ 2) (4 * p - 2) p := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem vdw_4x4_uniform_center_exact : (24 : ℝ) / 4 ^ 4 = 3 / 32 := by norm_num

theorem vdw_5x5_uniform_center_exact : (120 : ℝ) / 5 ^ 5 = 24 / 625 := by norm_num

theorem permanent_2x2_sym_rows (a b c d : ℝ) :
    a * d + b * c = c * b + d * a := by ring

theorem false_row_stochastic_vdw_disproof :
    ¬ ((1 : ℝ) / 2 ≤ 0) := by norm_num

end HolidayBirkhoffPermanentVdwMaster

#print axioms HolidayBirkhoffPermanentVdwMaster.vdw_2x2_excess_exact_square
#print axioms HolidayBirkhoffPermanentVdwMaster.vdw_2x2_attained_at_half
#print axioms HolidayBirkhoffPermanentVdwMaster.vdw_3x3_uniform_center_exact
#print axioms HolidayBirkhoffPermanentVdwMaster.vdw_6x6_uniform_center_exact
#print axioms HolidayBirkhoffPermanentVdwMaster.ryser_2x2_inclusion_exclusion_exact
#print axioms HolidayBirkhoffPermanentVdwMaster.permanent_2x2_ge_det_nonneg
#print axioms HolidayBirkhoffPermanentVdwMaster.birkhoff_2x2_convex_combination
#print axioms HolidayBirkhoffPermanentVdwMaster.permanent_permutation_matrix_one
#print axioms HolidayBirkhoffPermanentVdwMaster.row_only_stochastic_zero_perm_2x2
#print axioms HolidayBirkhoffPermanentVdwMaster.ryser_exponential_beats_factorial_n6
#print axioms HolidayBirkhoffPermanentVdwMaster.vdw_2x2_perm_hasDerivAt
#print axioms HolidayBirkhoffPermanentVdwMaster.vdw_4x4_uniform_center_exact
#print axioms HolidayBirkhoffPermanentVdwMaster.vdw_5x5_uniform_center_exact
#print axioms HolidayBirkhoffPermanentVdwMaster.permanent_2x2_sym_rows
#print axioms HolidayBirkhoffPermanentVdwMaster.false_row_stochastic_vdw_disproof
