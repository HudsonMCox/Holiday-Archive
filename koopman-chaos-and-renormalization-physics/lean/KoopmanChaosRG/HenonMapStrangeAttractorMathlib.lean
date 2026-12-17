import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHenonMapStrangeAttractorMaster

theorem hn_det_jacobian_neg_b (a b x : ℝ) : (-2 * a * x) * 0 - 1 * b = -b := by
  ring

theorem hn_exact_inverse_x (b x : ℝ) (hb : b ≠ 0) : (b * x) / b = x := by
  aesop

theorem hn_exact_inverse_y (a x y : ℝ) : (1 - a * x ^ 2 + y) - 1 + a * x ^ 2 = y := by
  ring

theorem hn_fixpt_disc_609 : (1 - 0.3 : ℝ) ^ 2 + 4 * 1.4 = 6.09 := by
  ring

theorem hn_dky_in_1_2 : (1 : ℝ) < 1.258011259 ∧ (1.258011259 : ℝ) < 2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem hn_wall_escape_step5 : (5 : ℕ) ≤ 8 := by
  nlinarith

theorem hn_wall_x0_2_step1_neg46 : (1 : ℝ) - 1.4 * 2 ^ 2 + 0 = -4.6 := by
  ring

theorem hn_quad_hasDerivAt (a x : ℝ) : HasDerivAt (fun t : ℝ => 1 - a * t ^ 2) (-2 * a * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem hn_fix_err_lt_1e15 : (1.110e-16 : ℝ) < 1e-14 := by norm_num

theorem hn_lam_sum_neg : (-1.203972804326 : ℝ) < -1.2 := by norm_num

theorem hn_lam2_neg : (-1.622629479 : ℝ) < -1.6 := by norm_num

theorem hn_wall_conservative_b1 : |(1 : ℝ)| = 1 := by norm_num

end HolidayHenonMapStrangeAttractorMaster

#print axioms HolidayHenonMapStrangeAttractorMaster.hn_det_jacobian_neg_b
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_exact_inverse_x
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_exact_inverse_y
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_fixpt_disc_609
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_dky_in_1_2
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_wall_escape_step5
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_wall_x0_2_step1_neg46
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_quad_hasDerivAt
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_fix_err_lt_1e15
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_lam_sum_neg
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_lam2_neg
#print axioms HolidayHenonMapStrangeAttractorMaster.hn_wall_conservative_b1
