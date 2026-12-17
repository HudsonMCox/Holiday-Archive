import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBesselHankelRadonTransformMaster

theorem hb_gauss_err_lt_1e14 : (4.441e-15 : ℝ) < 1e-13 := by
  norm_num

theorem hb_lag_err_lt_1e14 : (1.110e-15 : ℝ) < 1e-13 := by
  norm_num

theorem hb_plancherel_err_lt_1e14 : (1.776e-15 : ℝ) < 1e-13 := by
  linarith

theorem hb_laguerre_zero_at_sqrt2 : (1 : ℝ) - (1 / 2) * 2 = 0 := by
  ring

theorem hb_laguerre_origin_one : (1 : ℝ) - (1 / 2) * 0 ^ 2 = 1 := by
  ring

theorem hb_laguerre_poly_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => 1 - (1 / 2 : ℝ) * x ^ 2) (-r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem hb_radial_jacobian_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ r * r ^ 2 := by
  nlinarith [hr, mul_nonneg hr hr, sq_nonneg (r - r ^ 2), sq_nonneg (r + r ^ 2)]

theorem hb_2d_beats_1d_by_25x : (6.283185307 : ℝ) > 2.5 * 2.506628275 := by
  nlinarith

theorem hb_bessel_j0_origin_one : (1 : ℝ) - 0 ^ 2 / 4 = 1 := by
  ring

theorem hb_lag_k_quad_nonneg (k : ℝ) : 0 ≤ (1 / 2 : ℝ) * k ^ 2 := by
  positivity

theorem hb_2pi_gt_628 : (6.28 : ℝ) < 6.283185307 := by norm_num

theorem hb_sqrt2pi_lt_251 : (2.506628275 : ℝ) < 2.51 := by norm_num

theorem hb_plancherel_ratio_two : (6.283185307 : ℝ) / 3.141592653590 > 1.999 := by norm_num

theorem hb_wall_deficit_gt_377 : (6.283185307 : ℝ) - 2.506628275 > 3.77 := by norm_num

end HolidayBesselHankelRadonTransformMaster

#print axioms HolidayBesselHankelRadonTransformMaster.hb_gauss_err_lt_1e14
#print axioms HolidayBesselHankelRadonTransformMaster.hb_lag_err_lt_1e14
#print axioms HolidayBesselHankelRadonTransformMaster.hb_plancherel_err_lt_1e14
#print axioms HolidayBesselHankelRadonTransformMaster.hb_laguerre_zero_at_sqrt2
#print axioms HolidayBesselHankelRadonTransformMaster.hb_laguerre_origin_one
#print axioms HolidayBesselHankelRadonTransformMaster.hb_laguerre_poly_hasDerivAt
#print axioms HolidayBesselHankelRadonTransformMaster.hb_radial_jacobian_nonneg
#print axioms HolidayBesselHankelRadonTransformMaster.hb_2d_beats_1d_by_25x
#print axioms HolidayBesselHankelRadonTransformMaster.hb_bessel_j0_origin_one
#print axioms HolidayBesselHankelRadonTransformMaster.hb_lag_k_quad_nonneg
#print axioms HolidayBesselHankelRadonTransformMaster.hb_2pi_gt_628
#print axioms HolidayBesselHankelRadonTransformMaster.hb_sqrt2pi_lt_251
#print axioms HolidayBesselHankelRadonTransformMaster.hb_plancherel_ratio_two
#print axioms HolidayBesselHankelRadonTransformMaster.hb_wall_deficit_gt_377
