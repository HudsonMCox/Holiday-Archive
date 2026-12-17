import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.BesselHankelRadonTransform

theorem hb_laguerre_zero_at_sqrt2 : (1 : ℝ) - (1 / 2) * 2 = 0 := by
  ring

theorem hb_laguerre_origin_one : (1 : ℝ) - (1 / 2) * 0 ^ 2 = 1 := by
  ring

theorem hb_laguerre_poly_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => 1 - (1 / 2 : ℝ) * x ^ 2) (-r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem hb_radial_jacobian_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ r * r ^ 2 := by
  nlinarith [hr, mul_nonneg hr hr, sq_nonneg (r - r ^ 2), sq_nonneg (r + r ^ 2)]

theorem hb_bessel_j0_origin_one : (1 : ℝ) - 0 ^ 2 / 4 = 1 := by
  ring

theorem hb_lag_k_quad_nonneg (k : ℝ) : 0 ≤ (1 / 2 : ℝ) * k ^ 2 := by
  positivity

end RadonIntegralGeometry.BesselHankelRadonTransform

#print axioms RadonIntegralGeometry.BesselHankelRadonTransform.hb_laguerre_zero_at_sqrt2
#print axioms RadonIntegralGeometry.BesselHankelRadonTransform.hb_laguerre_origin_one
#print axioms RadonIntegralGeometry.BesselHankelRadonTransform.hb_laguerre_poly_hasDerivAt
#print axioms RadonIntegralGeometry.BesselHankelRadonTransform.hb_radial_jacobian_nonneg
#print axioms RadonIntegralGeometry.BesselHankelRadonTransform.hb_bessel_j0_origin_one
#print axioms RadonIntegralGeometry.BesselHankelRadonTransform.hb_lag_k_quad_nonneg
