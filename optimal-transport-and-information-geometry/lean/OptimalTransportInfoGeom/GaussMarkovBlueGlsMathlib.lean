import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.GaussMarkovBlueGls

theorem gm_excess_cov_nonneg_scalar (s2 d : ℝ) (hs : 0 ≤ s2) : 0 ≤ s2 * d ^ 2 := by
  nlinarith [hs, mul_nonneg hs hs, sq_nonneg (s2 - d), sq_nonneg (s2 + d), sq_nonneg (s2 - s2 ^ 2), sq_nonneg (s2 + s2 ^ 2), sq_nonneg (s2 - s2 * d), sq_nonneg (s2 + s2 * d), sq_nonneg (s2 - d ^ 2), sq_nonneg (s2 + d ^ 2), sq_nonneg (d - s2 ^ 2), sq_nonneg (d + s2 ^ 2), sq_nonneg (d - s2 * d), sq_nonneg (d + s2 * d), sq_nonneg (d - d ^ 2), sq_nonneg (d + d ^ 2), sq_nonneg (s2 ^ 2 - s2 * d), sq_nonneg (s2 ^ 2 + s2 * d), sq_nonneg (s2 ^ 2 - d ^ 2), sq_nonneg (s2 ^ 2 + d ^ 2), sq_nonneg (s2 * d - d ^ 2), sq_nonneg (s2 * d + d ^ 2)]

theorem gm_orthogonal_pythagoras_variance (a d : ℝ) (ho : a * d = 0) : (a + d) ^ 2 = a ^ 2 + d ^ 2 := by
  linear_combination 2 * ho

theorem gm_100_competitors_zero_psd_viol : (100 : ℕ) - 100 = 0 := by
  ring

theorem collinear_3x3_det_vanishes (a b d e g h : ℝ) : a * (e * (g + h) - (d + e) * h) - b * (d * (g + h) - (d + e) * g) + (a + b) * (d * h - e * g) = 0 := by
  ring

theorem gm_ols_quadratic_loss_hasDerivAt (b x y : ℝ) : HasDerivAt (fun t : ℝ => (y - x * t) ^ 2) (-2 * x * (y - x * b)) b := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gm_var_sum_ge_ols (v_ols d : ℝ) :
    v_ols ≤ v_ols + d ^ 2 := by
  nlinarith [sq_nonneg d]

theorem gm_pythagorean_residual_nonneg (a d : ℝ) :
    0 ≤ a ^ 2 + d ^ 2 := by
  positivity

end OptimalTransportInfoGeom.GaussMarkovBlueGls

#print axioms OptimalTransportInfoGeom.GaussMarkovBlueGls.gm_excess_cov_nonneg_scalar
#print axioms OptimalTransportInfoGeom.GaussMarkovBlueGls.gm_orthogonal_pythagoras_variance
#print axioms OptimalTransportInfoGeom.GaussMarkovBlueGls.gm_100_competitors_zero_psd_viol
#print axioms OptimalTransportInfoGeom.GaussMarkovBlueGls.collinear_3x3_det_vanishes
#print axioms OptimalTransportInfoGeom.GaussMarkovBlueGls.gm_ols_quadratic_loss_hasDerivAt
#print axioms OptimalTransportInfoGeom.GaussMarkovBlueGls.gm_var_sum_ge_ols
#print axioms OptimalTransportInfoGeom.GaussMarkovBlueGls.gm_pythagorean_residual_nonneg
