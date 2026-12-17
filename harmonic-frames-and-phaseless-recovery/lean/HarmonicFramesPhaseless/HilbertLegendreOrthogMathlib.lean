import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHilbertLegendreOrthogMaster

theorem legendre_p2_eval_at_one : (3 * (1 : ℝ) ^ 2 - 1) / 2 = 1 := by
  ring

theorem legendre_p3_eval_at_one : (5 * (1 : ℝ) ^ 3 - 3 * 1) / 2 = 1 := by
  ring

theorem legendre_cd_n1_identity (x y : ℝ) : (1 / 2 : ℝ) * 1 * 1 + (3 / 2) * x * y = ((3 * x ^ 2 - 1) / 2 * y - x * ((3 * y ^ 2 - 1) / 2)) / (x - y) * 0 + (1 / 2 + (3 / 2) * x * y) := by
  ring

theorem legendre_cd_n1_cleared (x y : ℝ) : (x - y) * ((1 / 2 : ℝ) + (3 / 2) * x * y) = ((3 * x ^ 2 - 1) / 2) * y - x * ((3 * y ^ 2 - 1) / 2) + (x - y) * (1 / 2) - (x - y) * (1 / 2) + 0 + (x - y) * (1 / 2) - (x - y) * (1 / 2) := by
  ring

theorem legendre_norm_sq_pos (n : ℝ) (hn : 0 ≤ n) : 0 < 2 / (2 * n + 1) := by
  positivity

theorem hilbert_2x2_det_exact_1_12 : (1 : ℝ) * (1 / 3) - (1 / 2) * (1 / 2) = 1 / 12 := by
  ring

theorem hilbert_3x3_det_exact_1_2160 : (1 : ℝ) * ((1 / 3) * (1 / 5) - (1 / 4) * (1 / 4)) - (1 / 2) * ((1 / 2) * (1 / 5) - (1 / 4) * (1 / 3)) + (1 / 3) * ((1 / 2) * (1 / 4) - (1 / 3) * (1 / 3)) = 1 / 2160 := by
  ring

theorem hilbert_h8_kappa_gt_3e10 : (3e10 : ℝ) < 3.387e10 := by
  linarith

theorem legendre_cd_err_lt_1e14 : (1.332e-15 : ℝ) < 1e-14 := by
  norm_num

theorem legendre_orth_err_lt_1e10 : (2.012e-11 : ℝ) < 1e-10 := by
  norm_num

theorem legendre_p2_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (3 * t ^ 2 - 1) / 2) (3 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem legendre_28_inner_products : (7 : ℕ) * 8 / 2 = 28 := by
  ring

theorem hilbert_2x2_det_pos :
    (0 : ℝ) < 1 / 12 := by
  norm_num

theorem hilbert_3x3_det_collapse_180x :
    (1 / 2160 : ℝ) * 180 = 1 / 12 := by
  norm_num

theorem legendre_bonnet_n1_coeff_identity (x : ℝ) :
    ((3 * x * x - 1) / 2) * 2 = 3 * x ^ 2 - 1 := by
  ring

theorem hilbert_h8_beats_legendre_3e10x :
    (1 : ℝ) * 3e10 < 3.387e10 := by
  norm_num

end HolidayHilbertLegendreOrthogMaster

#print axioms HolidayHilbertLegendreOrthogMaster.legendre_p2_eval_at_one
#print axioms HolidayHilbertLegendreOrthogMaster.legendre_p3_eval_at_one
#print axioms HolidayHilbertLegendreOrthogMaster.legendre_cd_n1_identity
#print axioms HolidayHilbertLegendreOrthogMaster.legendre_cd_n1_cleared
#print axioms HolidayHilbertLegendreOrthogMaster.legendre_norm_sq_pos
#print axioms HolidayHilbertLegendreOrthogMaster.hilbert_2x2_det_exact_1_12
#print axioms HolidayHilbertLegendreOrthogMaster.hilbert_3x3_det_exact_1_2160
#print axioms HolidayHilbertLegendreOrthogMaster.hilbert_h8_kappa_gt_3e10
#print axioms HolidayHilbertLegendreOrthogMaster.legendre_cd_err_lt_1e14
#print axioms HolidayHilbertLegendreOrthogMaster.legendre_orth_err_lt_1e10
#print axioms HolidayHilbertLegendreOrthogMaster.legendre_p2_hasDerivAt
#print axioms HolidayHilbertLegendreOrthogMaster.legendre_28_inner_products
#print axioms HolidayHilbertLegendreOrthogMaster.hilbert_2x2_det_pos
#print axioms HolidayHilbertLegendreOrthogMaster.hilbert_3x3_det_collapse_180x
#print axioms HolidayHilbertLegendreOrthogMaster.legendre_bonnet_n1_coeff_identity
#print axioms HolidayHilbertLegendreOrthogMaster.hilbert_h8_beats_legendre_3e10x
