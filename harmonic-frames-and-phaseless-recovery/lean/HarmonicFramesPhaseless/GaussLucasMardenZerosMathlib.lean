import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.GaussLucasMardenZeros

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

end HarmonicFramesPhaseless.GaussLucasMardenZeros

#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_centroid_x_exact_three
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_centroid_y_exact_two
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_vieta_foci_sum_eq_centroid
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_cubic_hasDerivAt
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_triangle_area_18
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_midpoint_sum_invariance
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_quad_deriv_at_3_neg9
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_centroid_sq_dist_nonneg
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_foci_midpoint_exact
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_steiner_2a_exact_four
#print axioms HarmonicFramesPhaseless.GaussLucasMardenZeros.marden_barycentric_f1_f2_pos
