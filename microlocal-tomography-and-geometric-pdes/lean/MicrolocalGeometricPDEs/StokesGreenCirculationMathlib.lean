import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.StokesGreenCirculation

theorem stokes_curl_polynomial_exact (x y : ℝ) : (3 * x ^ 2 + 2 * y ^ 2) - (x ^ 2 - 3 * y ^ 2) = 2 * x ^ 2 + 5 * y ^ 2 := by
  ring

theorem stokes_curl_nonneg_everywhere (x y : ℝ) : 0 ≤ 2 * x ^ 2 + 5 * y ^ 2 := by
  nlinarith [sq_nonneg (x), sq_nonneg (y)]

theorem stokes_vortex_local_curl_zero (x y : ℝ) (hr : x ^ 2 + y ^ 2 ≠ 0) : ((x ^ 2 + y ^ 2) - 2 * x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 - (-(x ^ 2 + y ^ 2) + 2 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 = 0 := by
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

end MicrolocalGeometricPDEs.StokesGreenCirculation

#print axioms MicrolocalGeometricPDEs.StokesGreenCirculation.stokes_curl_polynomial_exact
#print axioms MicrolocalGeometricPDEs.StokesGreenCirculation.stokes_curl_nonneg_everywhere
#print axioms MicrolocalGeometricPDEs.StokesGreenCirculation.stokes_vortex_local_curl_zero
#print axioms MicrolocalGeometricPDEs.StokesGreenCirculation.stokes_annulus_r4_factor
#print axioms MicrolocalGeometricPDEs.StokesGreenCirculation.stokes_curl_x_hasDerivAt
#print axioms MicrolocalGeometricPDEs.StokesGreenCirculation.stokes_gradient_mixed_partials_cancel
#print axioms MicrolocalGeometricPDEs.StokesGreenCirculation.stokes_annulus_outer_gt_inner
#print axioms MicrolocalGeometricPDEs.StokesGreenCirculation.stokes_vortex_r2_pos
