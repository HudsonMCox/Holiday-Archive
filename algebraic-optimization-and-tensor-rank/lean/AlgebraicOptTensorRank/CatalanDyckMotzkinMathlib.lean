import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCatalanDyckMotzkinMaster

theorem catalan_c8_ballot_ratio_9x : (9 : ℕ) * 1430 = 12870 := by
  ring

theorem catalan_andre_reflection_c8_exact : (12870 : ℕ) - 11440 = 1430 := by
  ring

theorem catalan_hankel_2x2_det_one : (1 : ℤ) * 2 - 1 * 1 = 1 := by
  ring

theorem catalan_hankel_3x3_det_one : (1 : ℤ) * (2 * 14 - 5 * 5) - 1 * (1 * 14 - 5 * 2) + 2 * (1 * 5 - 2 * 2) = 1 := by
  ring

theorem catalan_shifted_hankel_2x2_det_one : (1 : ℤ) * 5 - 2 * 2 = 1 := by
  ring

theorem catalan_gen_func_quadratic_identity (x c : ℝ) (h : x * c ^ 2 - c + 1 = 0) : c = 1 + x * c ^ 2 := by
  linear_combination -h

theorem catalan_c4_segner_convolution : (1 : ℕ) * 5 + 1 * 2 + 2 * 1 + 5 * 1 = 14 := by
  ring

theorem catalan_c5_segner_convolution : (1 : ℕ) * 14 + 1 * 5 + 2 * 2 + 5 * 1 + 14 * 1 = 42 := by
  ring

theorem bertrand_ballot_tie_zero_prob (p : ℝ) : (p - p) / (p + p) = 0 := by
  ring

theorem catalan_quad_hasDerivAt (x c : ℝ) : HasDerivAt (fun t : ℝ => x * t ^ 2 - t + 1) (2 * x * c - 1) c := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem catalan_c8_invalid_paths_gt_88pct : (88 : ℕ) * 12870 < 11440 * 100 := by
  aesop

theorem catalan_rec_ratio_c7_to_c8 : (429 : ℕ) * 30 = 1430 * 9 := by
  ring

theorem catalan_shifted_hankel_3x3_det_one :
    (1 : ℤ) * (5 * 42 - 14 * 14) - 2 * (2 * 42 - 14 * 5) + 5 * (2 * 14 - 5 * 5) = 1 := by
  norm_num

theorem catalan_c6_segner_convolution :
    (1 : ℕ) * 42 + 1 * 14 + 2 * 5 + 5 * 2 + 14 * 1 + 42 * 1 = 132 := by
  norm_num

theorem catalan_narayana_sum_n4 :
    (1 : ℕ) + 6 + 6 + 1 = 14 := by
  norm_num

theorem bertrand_ballot_strict_lead_pos (p q : ℝ) (hpq : q < p) (hsum : 0 < p + q) :
    0 < (p - q) / (p + q) := by
  have hnum : 0 < p - q := by linarith
  exact div_pos hnum hsum

end HolidayCatalanDyckMotzkinMaster

#print axioms HolidayCatalanDyckMotzkinMaster.catalan_c8_ballot_ratio_9x
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_andre_reflection_c8_exact
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_hankel_2x2_det_one
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_hankel_3x3_det_one
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_shifted_hankel_2x2_det_one
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_gen_func_quadratic_identity
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_c4_segner_convolution
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_c5_segner_convolution
#print axioms HolidayCatalanDyckMotzkinMaster.bertrand_ballot_tie_zero_prob
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_quad_hasDerivAt
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_c8_invalid_paths_gt_88pct
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_rec_ratio_c7_to_c8
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_shifted_hankel_3x3_det_one
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_c6_segner_convolution
#print axioms HolidayCatalanDyckMotzkinMaster.catalan_narayana_sum_n4
#print axioms HolidayCatalanDyckMotzkinMaster.bertrand_ballot_strict_lead_pos
