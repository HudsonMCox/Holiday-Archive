import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.AbelRadonInversion

theorem abel_f1_origin_4_3 : (4 : ℝ) / 3 * (1 - 0 ^ 2) = 4 / 3 := by
  ring

theorem abel_f2_origin_16_15 : (16 : ℝ) / 15 * (1 - 0 ^ 2) = 16 / 15 := by
  ring

theorem abel_f1_profile_nonneg (r : ℝ) (h : r ^ 2 ≤ 1) : 0 ≤ 1 - r ^ 2 := by
  positivity

theorem abel_f2_profile_nonneg (r : ℝ) : 0 ≤ (1 - r ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (1 - r), sq_nonneg (1 + r), sq_nonneg (1 - r ^ 2), sq_nonneg (1 + r ^ 2), sq_nonneg (r - r ^ 2), sq_nonneg (r + r ^ 2)]

theorem abel_poly_f1_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * r) r := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem abel_mass_disk_coeff_half : (2 : ℝ) * (4 / 3) * (3 / 16) = 1 / 2 := by
  ring

theorem abel_f1_at_half_exact : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num

theorem abel_f2_at_half_exact : ((1 : ℝ) - (1 / 2) ^ 2) ^ 2 = 9 / 16 := by norm_num

theorem abel_semigroup_prefactor_pos : (0 : ℝ) < 1 / 2 := by norm_num

end RadonIntegralGeometry.AbelRadonInversion

#print axioms RadonIntegralGeometry.AbelRadonInversion.abel_f1_origin_4_3
#print axioms RadonIntegralGeometry.AbelRadonInversion.abel_f2_origin_16_15
#print axioms RadonIntegralGeometry.AbelRadonInversion.abel_f1_profile_nonneg
#print axioms RadonIntegralGeometry.AbelRadonInversion.abel_f2_profile_nonneg
#print axioms RadonIntegralGeometry.AbelRadonInversion.abel_poly_f1_hasDerivAt
#print axioms RadonIntegralGeometry.AbelRadonInversion.abel_mass_disk_coeff_half
#print axioms RadonIntegralGeometry.AbelRadonInversion.abel_f1_at_half_exact
#print axioms RadonIntegralGeometry.AbelRadonInversion.abel_f2_at_half_exact
#print axioms RadonIntegralGeometry.AbelRadonInversion.abel_semigroup_prefactor_pos
