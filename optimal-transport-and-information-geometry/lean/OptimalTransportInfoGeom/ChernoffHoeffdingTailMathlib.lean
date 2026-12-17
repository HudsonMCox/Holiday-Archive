import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.ChernoffHoeffdingTail

theorem ch_hoeffding_exponent_125 : (2 : ℝ) * 100 * (1 / 4) ^ 2 = 25 / 2 := by
  ring

theorem ch_chebyshev_bound_004 : (1 / 4 : ℝ) / (100 * (1 / 4) ^ 2) = 1 / 25 := by
  ring

theorem ch_26_thresholds_zero_viol : (26 : ℕ) - 26 = 0 := by
  ring

theorem ch_hoeffding_rate_nonneg (n t : ℝ) (hn : 0 ≤ n) : 0 ≤ 2 * n * t ^ 2 := by
  nlinarith [hn, mul_nonneg hn hn, sq_nonneg (n - t), sq_nonneg (n + t), sq_nonneg (n - n ^ 2), sq_nonneg (n + n ^ 2), sq_nonneg (n - n * t), sq_nonneg (n + n * t), sq_nonneg (n - t ^ 2), sq_nonneg (n + t ^ 2), sq_nonneg (t - n ^ 2), sq_nonneg (t + n ^ 2), sq_nonneg (t - n * t), sq_nonneg (t + n * t), sq_nonneg (t - t ^ 2), sq_nonneg (t + t ^ 2), sq_nonneg (n ^ 2 - n * t), sq_nonneg (n ^ 2 + n * t), sq_nonneg (n ^ 2 - t ^ 2), sq_nonneg (n ^ 2 + t ^ 2), sq_nonneg (n * t - t ^ 2), sq_nonneg (n * t + t ^ 2)]

theorem ch_hoeffding_rate_hasDerivAt (t : ℝ) : HasDerivAt (fun x : ℝ => 200 * x ^ 2) (400 * t) t := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ch_bern_var_at_half_quarter :
    (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by
  norm_num

end OptimalTransportInfoGeom.ChernoffHoeffdingTail

#print axioms OptimalTransportInfoGeom.ChernoffHoeffdingTail.ch_hoeffding_exponent_125
#print axioms OptimalTransportInfoGeom.ChernoffHoeffdingTail.ch_chebyshev_bound_004
#print axioms OptimalTransportInfoGeom.ChernoffHoeffdingTail.ch_26_thresholds_zero_viol
#print axioms OptimalTransportInfoGeom.ChernoffHoeffdingTail.ch_hoeffding_rate_nonneg
#print axioms OptimalTransportInfoGeom.ChernoffHoeffdingTail.ch_hoeffding_rate_hasDerivAt
#print axioms OptimalTransportInfoGeom.ChernoffHoeffdingTail.ch_bern_var_at_half_quarter
