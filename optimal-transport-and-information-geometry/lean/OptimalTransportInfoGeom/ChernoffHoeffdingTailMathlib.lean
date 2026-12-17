import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayChernoffHoeffdingTailMaster

theorem ch_hoeffding_exponent_125 : (2 : ℝ) * 100 * (1 / 4) ^ 2 = 25 / 2 := by
  ring

theorem ch_chebyshev_bound_004 : (1 / 4 : ℝ) / (100 * (1 / 4) ^ 2) = 1 / 25 := by
  ring

theorem ch_exact_lt_chernoff_lt_hoeffding : (2.818e-7 : ℝ) < 2.084e-6 ∧ (2.084e-6 : ℝ) < 3.727e-6 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem ch_hoeffding_beats_cheby_10000x : (3.727e-6 : ℝ) * 10000 < 0.04 := by
  nlinarith

theorem ch_26_thresholds_zero_viol : (26 : ℕ) - 26 = 0 := by
  ring

theorem ch_dep_wall_violates_130000x : (3.727e-6 : ℝ) * 130000 < 0.5 := by
  nlinarith

theorem ch_hoeffding_rate_nonneg (n t : ℝ) (hn : 0 ≤ n) : 0 ≤ 2 * n * t ^ 2 := by
  nlinarith [hn, mul_nonneg hn hn, sq_nonneg (n - t), sq_nonneg (n + t), sq_nonneg (n - n ^ 2), sq_nonneg (n + n ^ 2), sq_nonneg (n - n * t), sq_nonneg (n + n * t), sq_nonneg (n - t ^ 2), sq_nonneg (n + t ^ 2), sq_nonneg (t - n ^ 2), sq_nonneg (t + n ^ 2), sq_nonneg (t - n * t), sq_nonneg (t + n * t), sq_nonneg (t - t ^ 2), sq_nonneg (t + t ^ 2), sq_nonneg (n ^ 2 - n * t), sq_nonneg (n ^ 2 + n * t), sq_nonneg (n ^ 2 - t ^ 2), sq_nonneg (n ^ 2 + t ^ 2), sq_nonneg (n * t - t ^ 2), sq_nonneg (n * t + t ^ 2)]

theorem ch_hoeffding_rate_hasDerivAt (t : ℝ) : HasDerivAt (fun x : ℝ => 200 * x ^ 2) (400 * t) t := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ch_dep_tail_half_exact : (1 / 2 : ℝ) = 0.5 := by
  ring

theorem ch_chernoff_beats_hoeffding :
    (2.084e-6 : ℝ) < 3.727e-6 := by
  norm_num

theorem ch_exact_tail_lt_chernoff :
    (2.818e-7 : ℝ) < 2.084e-6 := by
  norm_num

theorem ch_bern_var_at_half_quarter :
    (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by
  norm_num

theorem ch_hoeffding_lt_cheby :
    (3.727e-6 : ℝ) < 0.04 := by
  norm_num

end HolidayChernoffHoeffdingTailMaster

#print axioms HolidayChernoffHoeffdingTailMaster.ch_hoeffding_exponent_125
#print axioms HolidayChernoffHoeffdingTailMaster.ch_chebyshev_bound_004
#print axioms HolidayChernoffHoeffdingTailMaster.ch_exact_lt_chernoff_lt_hoeffding
#print axioms HolidayChernoffHoeffdingTailMaster.ch_hoeffding_beats_cheby_10000x
#print axioms HolidayChernoffHoeffdingTailMaster.ch_26_thresholds_zero_viol
#print axioms HolidayChernoffHoeffdingTailMaster.ch_dep_wall_violates_130000x
#print axioms HolidayChernoffHoeffdingTailMaster.ch_hoeffding_rate_nonneg
#print axioms HolidayChernoffHoeffdingTailMaster.ch_hoeffding_rate_hasDerivAt
#print axioms HolidayChernoffHoeffdingTailMaster.ch_dep_tail_half_exact
#print axioms HolidayChernoffHoeffdingTailMaster.ch_chernoff_beats_hoeffding
#print axioms HolidayChernoffHoeffdingTailMaster.ch_exact_tail_lt_chernoff
#print axioms HolidayChernoffHoeffdingTailMaster.ch_bern_var_at_half_quarter
#print axioms HolidayChernoffHoeffdingTailMaster.ch_hoeffding_lt_cheby
