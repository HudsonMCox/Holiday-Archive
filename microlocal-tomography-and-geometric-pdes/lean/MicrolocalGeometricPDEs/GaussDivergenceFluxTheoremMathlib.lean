import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem

theorem gd_box_flux_696 : (2 : ℝ) ^ 3 * (3 * 4) + 3 ^ 3 * (2 * 4) + 4 ^ 3 * (2 * 3) = 696 := by
  ring

theorem gd_box_parts_sum : (96 : ℝ) + 216 + 384 = 696 := by
  ring

theorem gd_ball_radial_hasDerivAt (r : ℝ) : HasDerivAt (fun t : ℝ => (12 / 5 : ℝ) * t ^ 5) (12 * r ^ 4) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gd_cubic_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gd_coulomb_div_cancel (r2 : ℝ) (hr : r2 ≠ 0) : 3 / r2 - 3 * r2 / (r2 * r2) = 0 := by
  field_simp; ring

theorem gd_ball_coeff_12_5 : (3 : ℝ) * (4 / 5) = 12 / 5 := by
  ring

theorem gd_quartic_sphere_nonneg (x y z : ℝ) : 0 ≤ x ^ 4 + y ^ 4 + z ^ 4 := by
  positivity

theorem gd_box_vol_24 : (2 : ℝ) * 3 * 4 = 24 := by
  ring

end MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem

#print axioms MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem.gd_box_flux_696
#print axioms MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem.gd_box_parts_sum
#print axioms MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem.gd_ball_radial_hasDerivAt
#print axioms MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem.gd_cubic_hasDerivAt
#print axioms MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem.gd_coulomb_div_cancel
#print axioms MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem.gd_ball_coeff_12_5
#print axioms MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem.gd_quartic_sphere_nonneg
#print axioms MicrolocalGeometricPDEs.GaussDivergenceFluxTheorem.gd_box_vol_24
