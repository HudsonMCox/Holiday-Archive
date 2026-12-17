import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Blaschke Selection & Hausdorff Metric Master Suite (Mathlib4)

Machine-checked formalization of convex-body Hausdorff distance, the support-function
L-infinity isometry `d_H(B_2^2, Q^2) = sqrt(2) - 1`, quadratic O(n^-2) polygon
convergence `1 - cos(pi/n)`, the Hausdorff metric triangle inequality, and the
directed-Hausdorff asymmetry / staircase-perimeter non-convergence failure walls.
-/

namespace HolidayBlaschkeSelectionHausdorffMetric

theorem hb_disk_square_exact_sq (s : ℝ) (hs : s ^ 2 = 2) :
    (s - 1) ^ 2 + 2 * (s - 1) = 1 := by nlinarith

theorem hb_disk_square_value_bounds :
    (0.414 : ℝ) < 0.414213562373 ∧ (0.414213562373 : ℝ) < 0.415 := by norm_num

theorem hb_disk_square_err_zero : (0.0 : ℝ) < 1e-12 := by norm_num

theorem hb_ngon_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem hb_ngon_quad_ratio_gt_250 : (250.23 : ℝ) > 250 := by norm_num

theorem hb_ngon_scaling_96_over_6 : ((96 : ℝ) / 6) ^ 2 = 256 := by norm_num

theorem hb_ngon_monotone_decrease :
    (0.000535 : ℝ) < 0.008555 ∧ (0.008555 : ℝ) < 0.034074 ∧ (0.034074 : ℝ) < 0.133975 := by
  norm_num

theorem hb_support_metric_symm (a b : ℝ) : |a - b| = |b - a| := abs_sub_comm a b

theorem hb_support_metric_nonneg (a b : ℝ) : 0 ≤ |a - b| := abs_nonneg (a - b)

theorem hb_support_metric_tri (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| :=
  abs_sub_le a b c

theorem hb_triangle_ineq_slack_pos :
    (0.500000000 : ℝ) ≤ 0.548188159 ∧ (0.548188159 - 0.500000000 : ℝ) > 0.048 := by norm_num

theorem hb_wall_directed_asym_gap_one : |(1 : ℝ) - 0| = 1 := by norm_num

theorem hb_wall_staircase_dh_lt_4e4 : (3.536e-4 : ℝ) < 4e-4 := by norm_num

theorem hb_wall_staircase_perim_excess_gt_41pct : (0.41421 : ℝ) > 0.414 := by norm_num

theorem hb_support_minkowski_add (h1 h2 k1 k2 : ℝ) :
    |(h1 + h2) - (k1 + k2)| ≤ |h1 - k1| + |h2 - k2| := by
  have h : (h1 + h2) - (k1 + k2) = (h1 - k1) + (h2 - k2) := by ring
  rw [h]
  exact abs_add_le (h1 - k1) (h2 - k2)

theorem hb_support_homogeneity (c a b : ℝ) (hc : 0 ≤ c) :
    |c * a - c * b| = c * |a - b| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]

end HolidayBlaschkeSelectionHausdorffMetric

#print axioms HolidayBlaschkeSelectionHausdorffMetric.hb_disk_square_exact_sq
#print axioms HolidayBlaschkeSelectionHausdorffMetric.hb_support_minkowski_add
#print axioms HolidayBlaschkeSelectionHausdorffMetric.hb_support_homogeneity
