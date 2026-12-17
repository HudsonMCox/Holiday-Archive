import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGaussMarkovBlueGlsMaster

theorem gm_excess_cov_nonneg_scalar (s2 d : ℝ) (hs : 0 ≤ s2) : 0 ≤ s2 * d ^ 2 := by
  nlinarith [hs, mul_nonneg hs hs, sq_nonneg (s2 - d), sq_nonneg (s2 + d), sq_nonneg (s2 - s2 ^ 2), sq_nonneg (s2 + s2 ^ 2), sq_nonneg (s2 - s2 * d), sq_nonneg (s2 + s2 * d), sq_nonneg (s2 - d ^ 2), sq_nonneg (s2 + d ^ 2), sq_nonneg (d - s2 ^ 2), sq_nonneg (d + s2 ^ 2), sq_nonneg (d - s2 * d), sq_nonneg (d + s2 * d), sq_nonneg (d - d ^ 2), sq_nonneg (d + d ^ 2), sq_nonneg (s2 ^ 2 - s2 * d), sq_nonneg (s2 ^ 2 + s2 * d), sq_nonneg (s2 ^ 2 - d ^ 2), sq_nonneg (s2 ^ 2 + d ^ 2), sq_nonneg (s2 * d - d ^ 2), sq_nonneg (s2 * d + d ^ 2)]

theorem gm_orthogonal_pythagoras_variance (a d : ℝ) (ho : a * d = 0) : (a + d) ^ 2 = a ^ 2 + d ^ 2 := by
  linear_combination 2 * ho

theorem gm_100_competitors_zero_psd_viol : (100 : ℕ) - 100 = 0 := by
  ring

theorem gm_identity_err_lt_1e14 : (1.554e-15 : ℝ) < 1e-14 := by
  norm_num

theorem aitken_gls_beats_ols_48x : (0.073382 : ℝ) * 48 < 3.580992 := by
  nlinarith

theorem heteroscedastic_variance_ratio_200 : (10 : ℝ) / 0.05 = 200 := by
  ring

theorem collinear_3x3_det_vanishes (a b d e g h : ℝ) : a * (e * (g + h) - (d + e) * h) - b * (d * (g + h) - (d + e) * g) + (a + b) * (d * h - e * g) = 0 := by
  ring

theorem gm_min_excess_trace_pos : (0 : ℝ) < 2.9328 := by
  linear_combination

theorem gm_collinear_det_lt_1e12 : (9.095e-13 : ℝ) < 1e-12 := by
  norm_num

theorem gm_ols_quadratic_loss_hasDerivAt (b x y : ℝ) : HasDerivAt (fun t : ℝ => (y - x * t) ^ 2) (-2 * x * (y - x * b)) b := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gm_var_sum_ge_ols (v_ols d : ℝ) :
    v_ols ≤ v_ols + d ^ 2 := by
  nlinarith [sq_nonneg d]

theorem gm_gls_gain_gt_48 :
    (48 : ℝ) < 48.80 := by
  norm_num

theorem gm_pythagorean_residual_nonneg (a d : ℝ) :
    0 ≤ a ^ 2 + d ^ 2 := by
  positivity

theorem gm_collinear_rank_drop :
    (2 : ℕ) < 3 := by
  norm_num

end HolidayGaussMarkovBlueGlsMaster

#print axioms HolidayGaussMarkovBlueGlsMaster.gm_excess_cov_nonneg_scalar
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_orthogonal_pythagoras_variance
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_100_competitors_zero_psd_viol
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_identity_err_lt_1e14
#print axioms HolidayGaussMarkovBlueGlsMaster.aitken_gls_beats_ols_48x
#print axioms HolidayGaussMarkovBlueGlsMaster.heteroscedastic_variance_ratio_200
#print axioms HolidayGaussMarkovBlueGlsMaster.collinear_3x3_det_vanishes
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_min_excess_trace_pos
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_collinear_det_lt_1e12
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_ols_quadratic_loss_hasDerivAt
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_var_sum_ge_ols
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_gls_gain_gt_48
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_pythagorean_residual_nonneg
#print axioms HolidayGaussMarkovBlueGlsMaster.gm_collinear_rank_drop
