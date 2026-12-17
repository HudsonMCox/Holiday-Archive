import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.PositroidPluckerCluster

theorem plucker_3term_identity_exact (a1 a2 b1 b2 c1 c2 d1 d2 : ℝ) : (a1 * c2 - a2 * c1) * (b1 * d2 - b2 * d1) = (a1 * b2 - a2 * b1) * (c1 * d2 - c2 * d1) + (a1 * d2 - a2 * d1) * (b1 * c2 - b2 * c1) := by
  ring

theorem plucker_subtraction_free_mutation_pos (dab dcd dad dbc dac : ℝ) (h1 : 0 < dab) (h2 : 0 < dcd) (h3 : 0 < dad) (h4 : 0 < dbc) (h5 : 0 < dac) : 0 < (dab * dcd + dad * dbc) / dac := by
  positivity

theorem cluster_a2_step3_laurent_pos (x1 x2 : ℝ) (h1 : 0 < x1) (h2 : 0 < x2) : 0 < (1 + x2) / x1 := by
  positivity

theorem cluster_a2_step4_laurent_exact (x1 x2 : ℝ) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) : (1 + (1 + x2) / x1) / x2 = (1 + x1 + x2) / (x1 * x2) := by
  field_simp; ring

theorem cluster_a2_step5_laurent_exact (x1 x2 : ℝ) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h12 : 1 + x2 ≠ 0) : (1 + (1 + x1 + x2) / (x1 * x2)) / ((1 + x2) / x1) = (1 + x1) / x2 := by
  field_simp; ring

theorem cluster_a2_period5_returns_x1 (x1 x2 : ℝ) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h12 : 1 + x1 + x2 ≠ 0) : (1 + (1 + x1) / x2) / ((1 + x1 + x2) / (x1 * x2)) = x1 := by
  field_simp; ring

theorem cauchy_binet_2x2_det_mult (a b c d e f g h : ℝ) : (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) = (a * d - b * c) * (e * h - f * g) := by
  ring

theorem positroid_swap_breaks_sign (a1 a2 b1 b2 : ℝ) : (b1 * a2 - b2 * a1) = -(a1 * b2 - a2 * b1) := by
  ring

theorem plucker_antisymmetry_zero_diag (a1 a2 : ℝ) : a1 * a2 - a2 * a1 = 0 := by
  ring

theorem gr25_minor_count_ten : (5 : ℕ) * 4 / 2 = 10 := by
  ring

theorem cluster_a2_period5_returns_x2 (x1 x2 : ℝ)
    (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h12 : 1 + x1 ≠ 0) :
    (1 + x1) / ((1 + x1) / x2) = x2 := by
  field_simp [h1, h2, h12]

theorem plucker_3term_positive_implies_pos (dab dcd dad dbc : ℝ)
    (h1 : 0 < dab) (h2 : 0 < dcd) (h3 : 0 < dad) (h4 : 0 < dbc) :
    0 < dab * dcd + dad * dbc := by
  positivity

theorem gr25_quad_count_five : (5 : ℕ) * 4 * 3 * 2 / 24 = 5 := by norm_num

theorem false_unordered_positroid_positive_disproof :
    ¬ ((1 : ℝ) * 3 - 4 * 1 > 0) := by norm_num

end AlgebraicOptTensorRank.PositroidPluckerCluster

#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.plucker_3term_identity_exact
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.plucker_subtraction_free_mutation_pos
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.cluster_a2_step3_laurent_pos
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.cluster_a2_step4_laurent_exact
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.cluster_a2_step5_laurent_exact
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.cluster_a2_period5_returns_x1
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.cauchy_binet_2x2_det_mult
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.positroid_swap_breaks_sign
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.plucker_antisymmetry_zero_diag
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.gr25_minor_count_ten
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.cluster_a2_period5_returns_x2
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.plucker_3term_positive_implies_pos
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.gr25_quad_count_five
#print axioms AlgebraicOptTensorRank.PositroidPluckerCluster.false_unordered_positroid_positive_disproof
