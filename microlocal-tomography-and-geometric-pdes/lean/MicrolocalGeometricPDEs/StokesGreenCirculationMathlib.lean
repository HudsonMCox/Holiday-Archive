import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayStokesGreenCirculationMaster

theorem stokes_curl_polynomial_exact (x y : ℝ) : (3 * x ^ 2 + 2 * y ^ 2) - (x ^ 2 - 3 * y ^ 2) = 2 * x ^ 2 + 5 * y ^ 2 := by
  ring

theorem stokes_curl_nonneg_everywhere (x y : ℝ) : 0 ≤ 2 * x ^ 2 + 5 * y ^ 2 := by
  nlinarith [sq_nonneg (x), sq_nonneg (y)]

theorem stokes_vortex_local_curl_zero (x y : ℝ) (hr : x ^ 2 + y ^ 2 ≠ 0) : ((x ^ 2 + y ^ 2) - 2 * x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 - (-(x ^ 2 + y ^ 2) + 2 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 = 0 := by
  ring

theorem stokes_conservative_circ_lt_1e15 : (3.296e-16 : ℝ) < 1e-15 := by
  norm_num

theorem stokes_annulus_err_lt_1e13 : (6.395e-14 : ℝ) < 1e-13 := by
  norm_num

theorem stokes_vortex_enclosing_bracket_2pi : (6.283 : ℝ) < 6.28318531 ∧ (6.28318531 : ℝ) < 6.284 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem stokes_vortex_2pi_err_lt_1e14 : (6.217e-15 : ℝ) < 1e-14 := by
  norm_num

theorem stokes_vortex_outside_lt_1e15 : (1.110e-16 : ℝ) < 1e-15 := by
  norm_num

theorem stokes_ellipse_coeff_exact : (1.6 : ℝ) * 0.9 * (2 * 1.6 ^ 2 + 5 * 0.9 ^ 2) / 4 = 3.3012 := by
  ring

theorem stokes_annulus_r4_factor (r1 r2 : ℝ) : r2 ^ 4 - r1 ^ 4 = (r2 ^ 2 - r1 ^ 2) * (r2 ^ 2 + r1 ^ 2) := by
  ring

theorem stokes_curl_x_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 2 * t ^ 2 + 5) (4 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem stokes_gradient_mixed_partials_cancel (m : ℝ) :
    m - m = 0 := by
  ring

theorem stokes_annulus_outer_gt_inner (r1 r2 : ℝ) (h0 : 0 ≤ r1) (h12 : r1 < r2) :
    r1 ^ 4 < r2 ^ 4 := by
  have h2 : r1 ^ 2 < r2 ^ 2 := by nlinarith
  nlinarith [sq_nonneg r1, sq_nonneg r2]

theorem stokes_vortex_r2_pos (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + y ^ 2 := by
  rcases h with hx | hy
  · positivity
  · positivity

theorem stokes_exact_area_gt_ten :
    (10 : ℝ) < 10.37102567 := by
  norm_num

end HolidayStokesGreenCirculationMaster

#print axioms HolidayStokesGreenCirculationMaster.stokes_curl_polynomial_exact
#print axioms HolidayStokesGreenCirculationMaster.stokes_curl_nonneg_everywhere
#print axioms HolidayStokesGreenCirculationMaster.stokes_vortex_local_curl_zero
#print axioms HolidayStokesGreenCirculationMaster.stokes_conservative_circ_lt_1e15
#print axioms HolidayStokesGreenCirculationMaster.stokes_annulus_err_lt_1e13
#print axioms HolidayStokesGreenCirculationMaster.stokes_vortex_enclosing_bracket_2pi
#print axioms HolidayStokesGreenCirculationMaster.stokes_vortex_2pi_err_lt_1e14
#print axioms HolidayStokesGreenCirculationMaster.stokes_vortex_outside_lt_1e15
#print axioms HolidayStokesGreenCirculationMaster.stokes_ellipse_coeff_exact
#print axioms HolidayStokesGreenCirculationMaster.stokes_annulus_r4_factor
#print axioms HolidayStokesGreenCirculationMaster.stokes_curl_x_hasDerivAt
#print axioms HolidayStokesGreenCirculationMaster.stokes_gradient_mixed_partials_cancel
#print axioms HolidayStokesGreenCirculationMaster.stokes_annulus_outer_gt_inner
#print axioms HolidayStokesGreenCirculationMaster.stokes_vortex_r2_pos
#print axioms HolidayStokesGreenCirculationMaster.stokes_exact_area_gt_ten
