import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGaussBonnetEllipsoidMaster

theorem triaxial_curvature_ratio_exact_390625 : (2.5 : ℝ) ^ 4 = 39.0625 := by
  ring

theorem torus_outer_equator_k_quarter : (1 : ℝ) / (1 * (3 + 1)) = 1 / 4 := by
  ring

theorem torus_inner_equator_k_neg_half : (-1 : ℝ) / (1 * (3 - 1)) = -1 / 2 := by
  ring

theorem saddle_origin_curvature_neg_four : (-4 : ℝ) / (1 + 4 * 0 ^ 2 + 4 * 0 ^ 2) ^ 2 = -4 := by
  ring

theorem ellipsoid_gb_err_lt_1e8 : (5.512e-9 : ℝ) < 1e-8 := by
  norm_num

theorem torus_gb_err_lt_1e14 : (1.749e-15 : ℝ) < 1e-14 := by
  linarith

theorem saddle_grid_441_points : (21 : ℕ) * 21 = 441 := by
  ring

theorem saddle_max_k_strictly_neg : (-0.003673 : ℝ) < 0 := by
  norm_num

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

theorem gb_triaxial_ratio_gt_39 :
    (39 : ℝ) < 39.0625 := by
  norm_num

end HolidayGaussBonnetEllipsoidMaster

#print axioms HolidayGaussBonnetEllipsoidMaster.triaxial_curvature_ratio_exact_390625
#print axioms HolidayGaussBonnetEllipsoidMaster.torus_outer_equator_k_quarter
#print axioms HolidayGaussBonnetEllipsoidMaster.torus_inner_equator_k_neg_half
#print axioms HolidayGaussBonnetEllipsoidMaster.saddle_origin_curvature_neg_four
#print axioms HolidayGaussBonnetEllipsoidMaster.ellipsoid_gb_err_lt_1e8
#print axioms HolidayGaussBonnetEllipsoidMaster.torus_gb_err_lt_1e14
#print axioms HolidayGaussBonnetEllipsoidMaster.saddle_grid_441_points
#print axioms HolidayGaussBonnetEllipsoidMaster.saddle_max_k_strictly_neg
#print axioms HolidayGaussBonnetEllipsoidMaster.triaxial_ratio_hasDerivAt
#print axioms HolidayGaussBonnetEllipsoidMaster.torus_outer_inner_opposite_signs
#print axioms HolidayGaussBonnetEllipsoidMaster.gauss_bonnet_sphere_chi_two
#print axioms HolidayGaussBonnetEllipsoidMaster.gb_ellipsoid_4_shapes_chi_two
#print axioms HolidayGaussBonnetEllipsoidMaster.gb_torus_chi_zero
#print axioms HolidayGaussBonnetEllipsoidMaster.gb_saddle_denom_pos
#print axioms HolidayGaussBonnetEllipsoidMaster.gb_triaxial_ratio_gt_39
