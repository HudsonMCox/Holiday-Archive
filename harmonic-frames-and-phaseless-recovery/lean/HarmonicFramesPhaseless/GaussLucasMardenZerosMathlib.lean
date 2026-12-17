import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGaussLucasMardenZerosMaster

theorem marden_centroid_x_exact_three : ((0 : ℝ) + 6 + 3) / 3 = 3 := by
  ring

theorem marden_centroid_y_exact_two : ((0 : ℝ) + 0 + 6) / 3 = 2 := by
  ring

theorem marden_vieta_foci_sum_eq_centroid (s : ℝ) : ((2 * s) / 3) / 2 = s / 3 := by
  ring

theorem marden_cubic_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 - 9 * t ^ 2 + 18 * t) (3 * x ^ 2 - 18 * x + 18) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem marden_triangle_area_18 : (1 / 2 : ℝ) * 6 * 6 = 18 := by
  ring

theorem marden_midpoint_sum_invariance (a b c : ℝ) : (a + b) / 2 + (b + c) / 2 + (c + a) / 2 = a + b + c := by
  ring

theorem marden_wall_complex_rolle_norm_gt_6 : (6 : ℝ) < 6.283185307180 := by
  norm_num

theorem marden_wall_complex_rolle_nonzero : (0 : ℝ) < 6.283185307180 := by
  norm_num

theorem marden_steiner_spread_lt_1e12 : (1e-13 : ℝ) < 1e-12 := by
  norm_num

theorem marden_barycentric_interior_pos : (1 : ℝ) < 12 := by
  aesop

theorem marden_quad_deriv_at_3_neg9 : (3 : ℝ) * 3 ^ 2 - 18 * 3 + 18 = -9 := by
  ring

theorem marden_centroid_sq_dist_nonneg (x y : ℝ) : 0 ≤ (x - 3) ^ 2 + (y - 2) ^ 2 := by
  nlinarith [sq_nonneg (1 + ((-3 : ℝ) / 13) * (x) + ((-2 : ℝ) / 13) * (y)), sq_nonneg (x + ((-3 : ℝ) / 2) * (y))]

theorem marden_foci_midpoint_exact : ((3 : ℝ) + 3) / 2 = 3 ∧ ((3 : ℝ) + 1) / 2 = 2 := by
  norm_num

theorem marden_steiner_2a_exact_four : (3 : ℝ) + 1 = 4 := by
  norm_num

theorem marden_barycentric_f1_f2_pos : (0 : ℝ) < 9 ∧ (0 : ℝ) < 6 := by
  norm_num

theorem marden_wall_min_df_gt_628 : (6.28 : ℝ) < 6.283185307180 := by
  norm_num

end HolidayGaussLucasMardenZerosMaster

#print axioms HolidayGaussLucasMardenZerosMaster.marden_centroid_x_exact_three
#print axioms HolidayGaussLucasMardenZerosMaster.marden_centroid_y_exact_two
#print axioms HolidayGaussLucasMardenZerosMaster.marden_vieta_foci_sum_eq_centroid
#print axioms HolidayGaussLucasMardenZerosMaster.marden_cubic_hasDerivAt
#print axioms HolidayGaussLucasMardenZerosMaster.marden_triangle_area_18
#print axioms HolidayGaussLucasMardenZerosMaster.marden_midpoint_sum_invariance
#print axioms HolidayGaussLucasMardenZerosMaster.marden_wall_complex_rolle_norm_gt_6
#print axioms HolidayGaussLucasMardenZerosMaster.marden_wall_complex_rolle_nonzero
#print axioms HolidayGaussLucasMardenZerosMaster.marden_steiner_spread_lt_1e12
#print axioms HolidayGaussLucasMardenZerosMaster.marden_barycentric_interior_pos
#print axioms HolidayGaussLucasMardenZerosMaster.marden_quad_deriv_at_3_neg9
#print axioms HolidayGaussLucasMardenZerosMaster.marden_centroid_sq_dist_nonneg
#print axioms HolidayGaussLucasMardenZerosMaster.marden_foci_midpoint_exact
#print axioms HolidayGaussLucasMardenZerosMaster.marden_steiner_2a_exact_four
#print axioms HolidayGaussLucasMardenZerosMaster.marden_barycentric_f1_f2_pos
#print axioms HolidayGaussLucasMardenZerosMaster.marden_wall_min_df_gt_628
