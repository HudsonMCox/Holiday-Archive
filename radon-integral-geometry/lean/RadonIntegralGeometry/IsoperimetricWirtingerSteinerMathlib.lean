import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.IsoperimetricWirtingerSteiner

theorem isop_circle_zero_deficit (r pi_v : ℝ) : (2 * pi_v * r) ^ 2 - 4 * pi_v * (pi_v * r ^ 2) = 0 := by
  ring

theorem isop_rect_am_gm_deficit (a b : ℝ) : 16 * a * b ≤ (2 * (a + b)) ^ 2 := by
  nlinarith [sq_nonneg (a + (-1 : ℝ) * (b))]

theorem isop_steiner_area_preserved : (4 : ℝ) * 3 = 12 := by
  ring

theorem isop_wall_fig8_signed_zero : (1 : ℝ) + (-1) = 0 := by
  ring

theorem isop_wall_fig8_err_two : (2 : ℝ) - 0 = 2 := by
  ring

theorem isop_circle_perim_sq_hasDerivAt (r : ℝ) : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem isop_am_gm_deficit_sq (a b : ℝ) : (2 * (a + b)) ^ 2 - 16 * a * b = 4 * (a - b) ^ 2 := by
  ring

theorem isop_thin_rect_perim_sq : (202 : ℝ) ^ 2 = 40804 := by
  norm_num

end RadonIntegralGeometry.IsoperimetricWirtingerSteiner

#print axioms RadonIntegralGeometry.IsoperimetricWirtingerSteiner.isop_circle_zero_deficit
#print axioms RadonIntegralGeometry.IsoperimetricWirtingerSteiner.isop_rect_am_gm_deficit
#print axioms RadonIntegralGeometry.IsoperimetricWirtingerSteiner.isop_steiner_area_preserved
#print axioms RadonIntegralGeometry.IsoperimetricWirtingerSteiner.isop_wall_fig8_signed_zero
#print axioms RadonIntegralGeometry.IsoperimetricWirtingerSteiner.isop_wall_fig8_err_two
#print axioms RadonIntegralGeometry.IsoperimetricWirtingerSteiner.isop_circle_perim_sq_hasDerivAt
#print axioms RadonIntegralGeometry.IsoperimetricWirtingerSteiner.isop_am_gm_deficit_sq
#print axioms RadonIntegralGeometry.IsoperimetricWirtingerSteiner.isop_thin_rect_perim_sq
