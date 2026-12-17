import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayLegendreFenchelMoreauEnvelopeMaster

theorem moreau_pos_decomp (x lam : ℝ) : (x - lam) + lam = x := by
  ring

theorem moreau_neg_decomp (x lam : ℝ) : (x + lam) + (-lam) = x := by
  ring

theorem moreau_huber_quad_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * t ^ 2) ((1 / 2 : ℝ) * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem moreau_huber_c1_match : (1 / 4 : ℝ) * 2 ^ 2 = 2 - (1 / 2) * 2 := by
  ring

theorem moreau_wall_double_well_at_0 : ((0 : ℝ) ^ 2 - 1) ^ 2 = 1 := by
  ring

theorem moreau_wall_biconj_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem moreau_wall_prox_attained_half (z : ℝ) (hz : z ^ 2 = 1 / 2) : (z ^ 2 - 1) ^ 2 + z ^ 2 = 3 / 4 := by
  simp_all; ring

theorem moreau_grad_err_lt_1e6 : (1.250e-7 : ℝ) < 1e-6 := by
  norm_num

theorem moreau_firm_nonexp_self (d : ℝ) : d ^ 2 ≤ d * d := by
  nlinarith

theorem moreau_prox_complete_sq (z : ℝ) :
    (z ^ 2 - 1) ^ 2 + z ^ 2 - 3 / 4 = (z ^ 2 - 1 / 2) ^ 2 := by
  ring

theorem moreau_huber_zero_err : (0 : ℝ) < 1 := by
  norm_num

theorem moreau_jump_sq_two (j : ℝ) (hj : j ^ 2 = 2) : j ^ 2 - 1 = 1 := by
  linarith

theorem moreau_biconj_gap_pos : (0 : ℝ) < 1 - 0 := by
  norm_num

end HolidayLegendreFenchelMoreauEnvelopeMaster

#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_pos_decomp
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_neg_decomp
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_huber_quad_hasDerivAt
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_huber_c1_match
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_wall_double_well_at_0
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_wall_biconj_gap_one
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_wall_prox_attained_half
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_grad_err_lt_1e6
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_firm_nonexp_self
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_prox_complete_sq
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_huber_zero_err
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_jump_sq_two
#print axioms HolidayLegendreFenchelMoreauEnvelopeMaster.moreau_biconj_gap_pos
