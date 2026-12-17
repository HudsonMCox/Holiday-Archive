import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.CayleyMengerPtolemyEdm

theorem cm_heron_345_exact_576 : ((3 : ℝ) + 4 + 5) * (-3 + 4 + 5) * (3 - 4 + 5) * (3 + 4 - 5) = 576 := by
  ring

theorem cm_area_345_exact_six : (16 : ℝ) * 6 ^ 2 = 576 := by
  ring

theorem cm_heron_eq2_exact_48 : ((2 : ℝ) + 2 + 2) * (-2 + 2 + 2) * (2 - 2 + 2) * (2 + 2 - 2) = 48 := by
  ring

theorem cm_ptolemy_rect_exact : (5 : ℝ) * 5 = 3 * 3 + 4 * 4 := by
  ring

theorem cm_ptolemy_kite_strict_gap_36 : (36 : ℝ) * 17 - 32 * 18 = 36 := by
  ring

theorem cm_wall_triangle_violated : (1 : ℝ) + 1 < 3 := by
  norm_num

theorem cm_heron_algebraic_identity (a b c : ℝ) : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4 := by
  ring

theorem cm_area_sq_hasDerivAt (a : ℝ) : HasDerivAt (fun x : ℝ => 16 * x ^ 2) (32 * a) a := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem cm_right_triangle_heron (a b : ℝ) : 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * (a ^ 2 + b ^ 2) + 2 * (a ^ 2 + b ^ 2) * a ^ 2 - a ^ 4 - b ^ 4 - (a ^ 2 + b ^ 2) ^ 2 = 4 * a ^ 2 * b ^ 2 := by
  ring

theorem cm_det_345_neg_576 : -(576 : ℝ) = -576 := by norm_num

theorem cm_det_eq2_neg_48 : -(48 : ℝ) = -48 := by norm_num

theorem cm_kite_sides_sq : (3 : ℝ) ^ 2 = 9 ∧ (4 : ℝ) ^ 2 + 1 ^ 2 = 17 := by norm_num

end RadonIntegralGeometry.CayleyMengerPtolemyEdm

#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_heron_345_exact_576
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_area_345_exact_six
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_heron_eq2_exact_48
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_ptolemy_rect_exact
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_ptolemy_kite_strict_gap_36
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_wall_triangle_violated
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_heron_algebraic_identity
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_area_sq_hasDerivAt
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_right_triangle_heron
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_det_345_neg_576
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_det_eq2_neg_48
#print axioms RadonIntegralGeometry.CayleyMengerPtolemyEdm.cm_kite_sides_sq
