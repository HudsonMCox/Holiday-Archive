import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.DeRhamMayerVietorisCohomology

theorem mv_s2_euler_octa_two : (6 : ℤ) - 12 + 8 = 2 := by
  ring

theorem mv_s2_betti_euler_two : (1 : ℤ) - 0 + 1 = 2 := by
  ring

theorem mv_s2_inclusion_exclusion : (1 : ℤ) + 1 - 0 = 2 := by
  ring

theorem mv_t2_euler_grid_zero : (9 : ℤ) - 27 + 18 = 0 := by
  ring

theorem mv_t2_betti_euler_zero : (1 : ℤ) - 2 + 1 = 0 := by
  ring

theorem mv_t2_inclusion_exclusion : (0 : ℤ) + 0 - 0 = 0 := by
  ring

theorem mv_hemisphere_euler_one : (5 : ℤ) - 8 + 4 = 1 := by
  ring

theorem mv_equator_s1_euler_zero : (4 : ℤ) - 4 + 0 = 0 := by
  ring

theorem mv_wall_naive_b2_s2_misses_one : (0 : ℤ) + 0 < 1 := by
  aesop

theorem mv_wall_wedge_chi_err_one : ((1 : ℤ) + 1) - (1 + 1 - 1) = 1 := by
  ring

theorem mv_exact_seq_alt_sum_zero (a b c d : ℤ) (h : b = a + c) (h2 : d = c) : a - b + d = 0 := by
  linear_combination -h + h2

theorem mv_torus_overlap_two_circles : (2 : ℤ) - 2 + 0 = 0 := by
  ring

theorem mv_s2_connecting_rank_one : (1 : ℤ) = 1 - 0 := by norm_num

theorem mv_t2_genus_one_euler : (2 : ℤ) - 2 * 1 = 0 := by norm_num

theorem mv_s2_genus_zero_euler : (2 : ℤ) - 2 * 0 = 2 := by norm_num

theorem mv_t2_b1_equals_two : (1 : ℤ) + 1 = 2 := by norm_num

end SheafHomologicalCoding.DeRhamMayerVietorisCohomology

#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_s2_euler_octa_two
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_s2_betti_euler_two
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_s2_inclusion_exclusion
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_t2_euler_grid_zero
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_t2_betti_euler_zero
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_t2_inclusion_exclusion
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_hemisphere_euler_one
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_equator_s1_euler_zero
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_wall_naive_b2_s2_misses_one
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_wall_wedge_chi_err_one
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_exact_seq_alt_sum_zero
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_torus_overlap_two_circles
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_s2_connecting_rank_one
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_t2_genus_one_euler
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_s2_genus_zero_euler
#print axioms SheafHomologicalCoding.DeRhamMayerVietorisCohomology.mv_t2_b1_equals_two
