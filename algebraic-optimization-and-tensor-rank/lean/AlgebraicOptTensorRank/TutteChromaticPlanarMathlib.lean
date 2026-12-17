import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.TutteChromaticPlanar

theorem chromatic_k4_expanded_identity (k : ℝ) : k * (k - 1) * (k - 2) * (k - 3) = k ^ 4 - 6 * k ^ 3 + 11 * k ^ 2 - 6 * k := by
  ring

theorem chromatic_c5_expanded_identity (k : ℝ) : (k - 1) ^ 5 - (k - 1) = k ^ 5 - 5 * k ^ 4 + 10 * k ^ 3 - 10 * k ^ 2 + 4 * k := by
  ring

theorem chromatic_k4_at_4_equals_24 : (4 : ℤ) * 3 * 2 * 1 = 24 := by
  ring

theorem chromatic_c5_odd_cycle_no_2color : ((2 : ℤ) - 1) ^ 5 - (2 - 1) = 0 := by
  ring

theorem chromatic_c5_at_3_equals_30 : ((3 : ℤ) - 1) ^ 5 - (3 - 1) = 30 := by
  ring

theorem euler_planar_edge_bound_from_triangulation (V E F : ℤ) (he : V - E + F = 2) (hf : 3 * F ≤ 2 * E) : E ≤ 3 * V - 6 := by
  nlinarith

theorem euler_triangle_free_edge_bound (V E F : ℤ) (he : V - E + F = 2) (hf : 4 * F ≤ 2 * E) : E ≤ 2 * V - 4 := by
  nlinarith

theorem kuratowski_k5_violates_planar_bound : (3 * 5 - 6 : ℤ) < 10 := by
  aesop

theorem kuratowski_k33_violates_tri_free_bound : (2 * 6 - 4 : ℤ) < 9 := by
  aesop

theorem platonic_icosahedron_euler_exact : (12 : ℤ) - 30 + 20 = 2 := by
  ring

theorem chromatic_k4_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4 - 6 * x ^ 3 + 11 * x ^ 2 - 6 * x) (4 * k ^ 3 - 18 * k ^ 2 + 22 * k - 6) k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem chromatic_k5_at_4_vanishes : (4 : ℤ) * 3 * 2 * 1 * 0 = 0 := by
  ring

theorem platonic_all_five_euler_two :
    (4 : ℤ) - 6 + 4 = 2 ∧ (8 : ℤ) - 12 + 6 = 2 ∧ (6 : ℤ) - 12 + 8 = 2
      ∧ (20 : ℤ) - 30 + 12 = 2 ∧ (12 : ℤ) - 30 + 20 = 2 := by
  norm_num

theorem chromatic_k4_three_colors_zero :
    (3 : ℤ) * (3 - 1) * (3 - 2) * (3 - 3) = 0 := by
  norm_num

theorem chromatic_c5_at_4_equals_240 :
    ((4 : ℤ) - 1) ^ 5 - (4 - 1) = 240 := by
  norm_num

theorem euler_planar_min_degree_le_five (V E : ℤ) (hV : 3 ≤ V) (hE : E ≤ 3 * V - 6) :
    2 * E < 6 * V := by
  linarith

end AlgebraicOptTensorRank.TutteChromaticPlanar

#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.chromatic_k4_expanded_identity
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.chromatic_c5_expanded_identity
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.chromatic_k4_at_4_equals_24
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.chromatic_c5_odd_cycle_no_2color
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.chromatic_c5_at_3_equals_30
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.euler_planar_edge_bound_from_triangulation
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.euler_triangle_free_edge_bound
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.kuratowski_k5_violates_planar_bound
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.kuratowski_k33_violates_tri_free_bound
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.platonic_icosahedron_euler_exact
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.chromatic_k4_hasDerivAt
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.chromatic_k5_at_4_vanishes
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.platonic_all_five_euler_two
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.chromatic_k4_three_colors_zero
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.chromatic_c5_at_4_equals_240
#print axioms AlgebraicOptTensorRank.TutteChromaticPlanar.euler_planar_min_degree_le_five
