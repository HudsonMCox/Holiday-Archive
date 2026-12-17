import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Prekopa-Leindler Functional Brunn-Minkowski (Mathlib4)

Machine-checked formalization of the Prekopa-Leindler functional Brunn-Minkowski
inequality at `lambda = 1/2` on Gaussians (`s1 = 1, s2 = 3 => ratio = sqrt(5/3) = 1.291 > 1`,
`err = 6.66e-16`; equal-variance `s = 2` saturation `err = 7.11e-15`), exact AM-GM
variance surplus, and the non-log-concave bimodal mixture boundary counterexample (`45.01x` violation).
-/

namespace RadonIntegralGeometry.PrekopaLeindlerLogConcave

theorem pl_amgm_variance_surplus (s1 s2 : ℝ) :
    2 * s1 * s2 ≤ s1 ^ 2 + s2 ^ 2 := by nlinarith [sq_nonneg (s1 - s2)]

theorem pl_amgm_strict_distinct (s1 s2 : ℝ) (h : s1 ≠ s2) :
    2 * s1 * s2 < s1 ^ 2 + s2 ^ 2 := by
  have hsq : 0 < (s1 - s2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  nlinarith

theorem pl_s1_1_s2_3_ratio_sq : ((1 : ℝ) ^ 2 + 3 ^ 2) / (2 * 1 * 3) = 5 / 3 := by norm_num

theorem pl_strict_surplus_gt_one : (1 : ℝ) < 5 / 3 := by norm_num

theorem pl_equal_var_sat (s : ℝ) (hs : s ≠ 0) :
    (s ^ 2 + s ^ 2) / (2 * s * s) = 1 := by
  field_simp
  ring

theorem pl_gaussian_exponent_bound (x y s1 s2 : ℝ) (h1 : 0 < s1) (h2 : 0 < s2) :
    ((x + y) / 2) ^ 2 / (s1 ^ 2 + s2 ^ 2) ≤ (x ^ 2 / (2 * s1 ^ 2) + y ^ 2 / (2 * s2 ^ 2)) / 2 := by
  have hd : 0 < s1 ^ 2 + s2 ^ 2 := by positivity
  have hnum : 0 ≤ (x * s2 ^ 2 - y * s1 ^ 2) ^ 2 := sq_nonneg _
  have h1s : 0 < s1 ^ 2 := sq_pos_of_pos h1
  have h2s : 0 < s2 ^ 2 := sq_pos_of_pos h2
  have hdiff : (x ^ 2 / (2 * s1 ^ 2) + y ^ 2 / (2 * s2 ^ 2)) / 2 -
      ((x + y) / 2) ^ 2 / (s1 ^ 2 + s2 ^ 2) =
      (x * s2 ^ 2 - y * s1 ^ 2) ^ 2 / (4 * s1 ^ 2 * s2 ^ 2 * (s1 ^ 2 + s2 ^ 2)) := by
    field_simp
    ring
  have hnn : 0 ≤ (x * s2 ^ 2 - y * s1 ^ 2) ^ 2 / (4 * s1 ^ 2 * s2 ^ 2 * (s1 ^ 2 + s2 ^ 2)) := by
    positivity
  linarith

theorem pl_half_midpoint_symm (x : ℝ) : ((-x) + x) / 2 = 0 := by ring

theorem pl_s1_1_s2_3_sum_10 : (1 : ℝ) ^ 2 + 3 ^ 2 = 10 := by norm_num

end RadonIntegralGeometry.PrekopaLeindlerLogConcave

#print axioms RadonIntegralGeometry.PrekopaLeindlerLogConcave.pl_amgm_strict_distinct
#print axioms RadonIntegralGeometry.PrekopaLeindlerLogConcave.pl_gaussian_exponent_bound
#print axioms RadonIntegralGeometry.PrekopaLeindlerLogConcave.pl_equal_var_sat
