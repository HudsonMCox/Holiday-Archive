import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayOnsagerReciprocalLinearRespMaster

theorem onsager_sym_det_eleven : (5 : ℝ) * 3 - 2 * 2 = 11 := by
  ring

theorem onsager_entropy_prod_nonneg (x y : ℝ) : 0 ≤ 5 * x ^ 2 + 4 * x * y + 3 * y ^ 2 := by
  nlinarith [sq_nonneg (x + ((2 : ℝ) / 5) * (y)), sq_nonneg (y)]

theorem onsager_kelvin_thomson_exact (T L11 L12 : ℝ) (hT : T ≠ 0) (hL : L11 ≠ 0) : L12 / L11 = T * (L12 / (T * L11)) := by
  grind

theorem onsager_wall_hall_zero_diss (b x y : ℝ) : b * x * y + (-b) * y * x = 0 := by
  ring

theorem onsager_wall_hall_asym_eight : (4 : ℝ) - (-4) = 8 := by
  ring

theorem onsager_wall_bad_det_neg_one : (5 : ℝ) * 3 - 4 * 4 = -1 := by
  ring

theorem onsager_wall_second_law_neg_three : (5 : ℝ) * 3 ^ 2 + 8 * 3 * (-4) + 3 * (-4) ^ 2 = -3 := by
  ring

theorem onsager_min_eig_gt_176 : (1.76 : ℝ) < 1.763932438482 := by
  norm_num

theorem onsager_kelvin_err_lt_1e15 : (5.551e-17 : ℝ) < 1e-15 := by
  norm_num

theorem onsager_entropy_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 5 * t ^ 2) (10 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem onsager_trace_eight : (5 : ℝ) + 3 = 8 := by
  ring

theorem onsager_second_law_det_pos : (0 : ℝ) < 11 := by
  aesop

theorem onsager_entropy_complete_sq (x y : ℝ) :
    5 * (5 * x ^ 2 + 4 * x * y + 3 * y ^ 2) = (5 * x + 2 * y) ^ 2 + 11 * y ^ 2 := by
  ring

theorem onsager_min_eig_charpoly (e s : ℝ) (hs : s ^ 2 = 5) (he : e = 4 - s) :
    e ^ 2 - 8 * e + 11 = 0 := by
  subst he
  nlinarith [hs]

theorem onsager_bad_det_neg : (5 : ℝ) * 3 - 4 * 4 < 0 := by
  norm_num

theorem onsager_hall_skew_sum_zero (b : ℝ) : b + (-b) = 0 := by
  ring

end HolidayOnsagerReciprocalLinearRespMaster

#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_sym_det_eleven
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_entropy_prod_nonneg
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_kelvin_thomson_exact
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_wall_hall_zero_diss
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_wall_hall_asym_eight
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_wall_bad_det_neg_one
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_wall_second_law_neg_three
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_min_eig_gt_176
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_kelvin_err_lt_1e15
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_entropy_hasDerivAt
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_trace_eight
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_second_law_det_pos
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_entropy_complete_sq
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_min_eig_charpoly
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_bad_det_neg
#print axioms HolidayOnsagerReciprocalLinearRespMaster.onsager_hall_skew_sum_zero
