import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayPerronFrobeniusPrimitiveMixingMaster

theorem pf_markov_row_sum_one : (1 / 2 : ℝ) + 1 / 2 + 0 = 1 := by
  ring

theorem pf_stationary_fixed_point : (1 / 2 : ℝ) * (1 / 3) + (1 / 2) * (1 / 3) = 1 / 3 := by
  ring

theorem pf_p2_min_entry_quarter : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by
  ring

theorem pf_wielandt_n3_exact_five : ((3 : ℝ) - 1) ^ 2 + 1 = 5 := by
  ring

theorem pf_wielandt_curve_hasDerivAt (n : ℝ) : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 + 1) (2 * (n - 1)) n := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem pf_mix_err_40_lt_1e12 : (6.063205e-13 : ℝ) < 1e-12 := by
  norm_num

theorem pf_wall_c3_tv_exact_two_thirds : (1 / 2 : ℝ) * ((2 / 3) + (1 / 3) + (1 / 3)) = 2 / 3 := by
  ring

theorem pf_wall_tv_ratio_gt_1e12 : (1e12 : ℝ) < 1.099528e12 := by
  norm_num

theorem pf_spectral_gap_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by
  ring

theorem pf_wielandt_pos_for_all_n (n : ℝ) : 1 ≤ (n - 1) ^ 2 + 1 := by
  nlinarith [sq_nonneg (1 + (-1 : ℝ) * (n))]

theorem pf_trace_p_one : (1 / 2 : ℝ) + 0 + 1 / 2 = 1 := by
  ring

theorem pf_det_p_neg_quarter : (1 / 2 : ℝ) * (0 - 1 / 4) - (1 / 2) * (1 / 4 - 0) = -1 / 4 := by
  ring

theorem pf_wielandt_n4_exact_ten : ((4 : ℝ) - 1) ^ 2 + 1 = 10 := by
  norm_num

theorem pf_mix_bound_40_lt_1e12 : (9.094947e-13 : ℝ) < 1e-12 := by
  norm_num

theorem pf_wall_c3_exceeds_half : (1 / 2 : ℝ) < 2 / 3 := by
  norm_num

theorem pf_p_eig_sum_trace : (1 : ℝ) + (1 / 2) + (-1 / 2) = 1 := by
  norm_num

end HolidayPerronFrobeniusPrimitiveMixingMaster

#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_markov_row_sum_one
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_stationary_fixed_point
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_p2_min_entry_quarter
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_wielandt_n3_exact_five
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_wielandt_curve_hasDerivAt
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_mix_err_40_lt_1e12
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_wall_c3_tv_exact_two_thirds
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_wall_tv_ratio_gt_1e12
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_spectral_gap_half
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_wielandt_pos_for_all_n
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_trace_p_one
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_det_p_neg_quarter
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_wielandt_n4_exact_ten
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_mix_bound_40_lt_1e12
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_wall_c3_exceeds_half
#print axioms HolidayPerronFrobeniusPrimitiveMixingMaster.pf_p_eig_sum_trace
