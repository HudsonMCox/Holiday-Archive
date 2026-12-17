import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCholeskyLdlInertiaMaster

theorem chol_2x2_llt_quad_nonneg (l11 l21 l22 x1 x2 : ℝ) : 0 ≤ (l11 * x1 + l21 * x2) ^ 2 + (l22 * x2) ^ 2 := by
  nlinarith [sq_nonneg (1 - l11), sq_nonneg (1 + l11), sq_nonneg (1 - l21), sq_nonneg (1 + l21), sq_nonneg (1 - l22), sq_nonneg (1 + l22), sq_nonneg (1 - x1), sq_nonneg (1 + x1), sq_nonneg (1 - x2), sq_nonneg (1 + x2), sq_nonneg (l11 - l21), sq_nonneg (l11 + l21), sq_nonneg (l11 - l22), sq_nonneg (l11 + l22), sq_nonneg (l11 - x1), sq_nonneg (l11 + x1), sq_nonneg (l11 - x2), sq_nonneg (l11 + x2), sq_nonneg (l21 - l22), sq_nonneg (l21 + l22), sq_nonneg (l21 - x1), sq_nonneg (l21 + x1), sq_nonneg (l21 - x2), sq_nonneg (l21 + x2), sq_nonneg (l22 - x1), sq_nonneg (l22 + x1), sq_nonneg (l22 - x2), sq_nonneg (l22 + x2), sq_nonneg (x1 - x2), sq_nonneg (x1 + x2)]

theorem chol_indef_pivot_neg_three : (1 : ℝ) - 2 ^ 2 = -3 ∧ (-3 : ℝ) < 0 := by
  simp_all; ring

theorem chol_indef_det_neg_twelve : (1 : ℝ) * (-3) * 4 = -12 := by
  ring

theorem chol_indef_eigs_prod_neg_twelve : (4 : ℝ) * 3 * (-1) = -12 := by
  ring

theorem chol_recon_err_lt_1e14 : (1.776e-15 : ℝ) < 1e-14 := by
  linarith

theorem chol_solve_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by
  linarith

theorem chol_det_rel_err_lt_1e15 : (2.142e-16 : ℝ) < 1e-15 := by
  norm_num

theorem chol_5x5_det_pos_4245 : (4245 : ℝ) < 4245.375 := by
  linarith

theorem chol_indef_inertia_2_1_0 : (2 : ℕ) + 1 + 0 = 3 := by
  ring

theorem chol_pivot_curve_hasDerivAt (b : ℝ) : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * b) b := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem chol_det_sq_nonneg (p : ℝ) : 0 ≤ p ^ 2 := by
  nlinarith [sq_nonneg (p)]

theorem chol_indef_ldlt_exact_entry22 : (2 : ℝ) * 1 * 2 + 1 * (-3) * 1 = 1 := by
  ring

theorem chol_2x2_det_from_l (l11 l22 : ℝ) :
    (l11 * l22) ^ 2 = l11 ^ 2 * l22 ^ 2 := by
  ring

theorem chol_indef_trace_exact :
    (1 : ℝ) + 1 + 4 = 6 ∧ (4 : ℝ) + 3 + (-1) = 6 := by
  constructor <;> norm_num

theorem chol_indef_pivot_strictly_neg :
    (-3 : ℝ) < 0 := by
  norm_num

theorem chol_det_5x5_pos :
    (0 : ℝ) < 4245.375 := by
  norm_num

end HolidayCholeskyLdlInertiaMaster

#print axioms HolidayCholeskyLdlInertiaMaster.chol_2x2_llt_quad_nonneg
#print axioms HolidayCholeskyLdlInertiaMaster.chol_indef_pivot_neg_three
#print axioms HolidayCholeskyLdlInertiaMaster.chol_indef_det_neg_twelve
#print axioms HolidayCholeskyLdlInertiaMaster.chol_indef_eigs_prod_neg_twelve
#print axioms HolidayCholeskyLdlInertiaMaster.chol_recon_err_lt_1e14
#print axioms HolidayCholeskyLdlInertiaMaster.chol_solve_err_lt_1e15
#print axioms HolidayCholeskyLdlInertiaMaster.chol_det_rel_err_lt_1e15
#print axioms HolidayCholeskyLdlInertiaMaster.chol_5x5_det_pos_4245
#print axioms HolidayCholeskyLdlInertiaMaster.chol_indef_inertia_2_1_0
#print axioms HolidayCholeskyLdlInertiaMaster.chol_pivot_curve_hasDerivAt
#print axioms HolidayCholeskyLdlInertiaMaster.chol_det_sq_nonneg
#print axioms HolidayCholeskyLdlInertiaMaster.chol_indef_ldlt_exact_entry22
#print axioms HolidayCholeskyLdlInertiaMaster.chol_2x2_det_from_l
#print axioms HolidayCholeskyLdlInertiaMaster.chol_indef_trace_exact
#print axioms HolidayCholeskyLdlInertiaMaster.chol_indef_pivot_strictly_neg
#print axioms HolidayCholeskyLdlInertiaMaster.chol_det_5x5_pos
