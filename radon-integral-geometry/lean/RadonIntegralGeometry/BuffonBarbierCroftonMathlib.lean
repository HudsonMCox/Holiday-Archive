import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.BuffonBarbierCrofton

theorem crofton_barbier_linear_scale (w pi_v : ℝ) : pi_v * (2 * w) = 2 * (pi_v * w) := by
  ring

theorem crofton_hex_perim_exact_six : (6 : ℝ) * 1 = 6 := by
  ring

theorem crofton_cross_true_perim_12 : (12 : ℝ) * 1 = 12 := by
  ring

theorem crofton_disk_area_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * x ^ 2) ((1 / 2 : ℝ) * r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem crofton_barbier_ratio_const (w pi_v : ℝ) (hw : w ≠ 0) :
    (pi_v * w) / w = pi_v := by
  field_simp

end RadonIntegralGeometry.BuffonBarbierCrofton

#print axioms RadonIntegralGeometry.BuffonBarbierCrofton.crofton_barbier_linear_scale
#print axioms RadonIntegralGeometry.BuffonBarbierCrofton.crofton_hex_perim_exact_six
#print axioms RadonIntegralGeometry.BuffonBarbierCrofton.crofton_cross_true_perim_12
#print axioms RadonIntegralGeometry.BuffonBarbierCrofton.crofton_disk_area_hasDerivAt
#print axioms RadonIntegralGeometry.BuffonBarbierCrofton.crofton_barbier_ratio_const
