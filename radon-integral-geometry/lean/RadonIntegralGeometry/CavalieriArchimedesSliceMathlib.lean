import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.CavalieriArchimedesSlice

theorem ca_archimedes_slice_sum (r z : ℝ) : (r ^ 2 - z ^ 2) + z ^ 2 = r ^ 2 := by
  ring

theorem ca_sphere_cyl_ratio_2_3 : ((4 / 3 : ℝ) * 27) / (2 * 27) = 2 / 3 := by
  ring

theorem ca_steinmetz_antideriv (z : ℝ) : HasDerivAt (fun t : ℝ => 4 * t - (4 / 3 : ℝ) * t ^ 3) (4 * (1 - z ^ 2)) z := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ca_steinmetz_vol_16_3 : (4 - 4 / 3 : ℝ) - (-4 + 4 / 3) = 16 / 3 := by
  ring

theorem ca_shear_factor_sq_10 : (1 : ℝ) + 3 ^ 2 = 10 := by
  ring

theorem ca_steinmetz_slice_nonneg (z : ℝ) (hz : z ^ 2 ≤ 1) : 0 ≤ 4 * (1 - z ^ 2) := by
  positivity

theorem ca_cone_plus_hemi_vol_27 : (2 / 3 : ℝ) * 27 + (1 / 3) * 27 = 27 := by
  ring

theorem ca_steinmetz_gt_five : (5 : ℝ) < 16 / 3 := by norm_num

theorem ca_shear_vol_invariant : (1 : ℝ) * 1 * 1 = 1 := by norm_num

end RadonIntegralGeometry.CavalieriArchimedesSlice

#print axioms RadonIntegralGeometry.CavalieriArchimedesSlice.ca_archimedes_slice_sum
#print axioms RadonIntegralGeometry.CavalieriArchimedesSlice.ca_sphere_cyl_ratio_2_3
#print axioms RadonIntegralGeometry.CavalieriArchimedesSlice.ca_steinmetz_antideriv
#print axioms RadonIntegralGeometry.CavalieriArchimedesSlice.ca_steinmetz_vol_16_3
#print axioms RadonIntegralGeometry.CavalieriArchimedesSlice.ca_shear_factor_sq_10
#print axioms RadonIntegralGeometry.CavalieriArchimedesSlice.ca_steinmetz_slice_nonneg
#print axioms RadonIntegralGeometry.CavalieriArchimedesSlice.ca_cone_plus_hemi_vol_27
#print axioms RadonIntegralGeometry.CavalieriArchimedesSlice.ca_steinmetz_gt_five
#print axioms RadonIntegralGeometry.CavalieriArchimedesSlice.ca_shear_vol_invariant
