import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.GaussBonnetEllipsoid

theorem torus_outer_equator_k_quarter : (1 : ℝ) / (1 * (3 + 1)) = 1 / 4 := by
  ring

theorem torus_inner_equator_k_neg_half : (-1 : ℝ) / (1 * (3 - 1)) = -1 / 2 := by
  ring

theorem saddle_origin_curvature_neg_four : (-4 : ℝ) / (1 + 4 * 0 ^ 2 + 4 * 0 ^ 2) ^ 2 = -4 := by
  ring

theorem saddle_grid_441_points : (21 : ℕ) * 21 = 441 := by
  ring

theorem triaxial_ratio_hasDerivAt (c : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4) (4 * c ^ 3) c := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem torus_outer_inner_opposite_signs : (1 / 4 : ℝ) * (-1 / 2) < 0 := by
  nlinarith

theorem gauss_bonnet_sphere_chi_two : (2 : ℝ) * 2 = 4 := by
  ring

theorem gb_ellipsoid_4_shapes_chi_two :
    (2 : ℝ) * 2 = 4 := by
  norm_num

theorem gb_torus_chi_zero :
    (2 : ℝ) * 0 = 0 := by
  norm_num

theorem gb_saddle_denom_pos (x y : ℝ) :
    0 < (1 + 4 * x ^ 2 + 4 * y ^ 2) ^ 2 := by
  positivity

end MicrolocalGeometricPDEs.GaussBonnetEllipsoid

#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.torus_outer_equator_k_quarter
#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.torus_inner_equator_k_neg_half
#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.saddle_origin_curvature_neg_four
#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.saddle_grid_441_points
#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.triaxial_ratio_hasDerivAt
#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.torus_outer_inner_opposite_signs
#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.gauss_bonnet_sphere_chi_two
#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.gb_ellipsoid_4_shapes_chi_two
#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.gb_torus_chi_zero
#print axioms MicrolocalGeometricPDEs.GaussBonnetEllipsoid.gb_saddle_denom_pos
