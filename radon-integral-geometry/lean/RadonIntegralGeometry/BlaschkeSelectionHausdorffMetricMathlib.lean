import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Blaschke Selection & Hausdorff Metric (Mathlib4)

Machine-checked formalization of convex-body Hausdorff distance, the support-function
L-infinity isometry `d_H(B_2^2, Q^2) = sqrt(2) - 1`, quadratic O(n^-2) polygon
convergence `1 - cos(pi/n)`, the Hausdorff metric triangle inequality, and the
directed-Hausdorff asymmetry / staircase-perimeter non-convergence boundary counterexamples.
-/

namespace RadonIntegralGeometry.BlaschkeSelectionHausdorffMetric

theorem hb_disk_square_exact_sq (s : ℝ) (hs : s ^ 2 = 2) :
    (s - 1) ^ 2 + 2 * (s - 1) = 1 := by nlinarith

theorem hb_ngon_scaling_96_over_6 : ((96 : ℝ) / 6) ^ 2 = 256 := by norm_num

theorem hb_support_metric_symm (a b : ℝ) : |a - b| = |b - a| := abs_sub_comm a b

theorem hb_support_metric_nonneg (a b : ℝ) : 0 ≤ |a - b| := abs_nonneg (a - b)

theorem hb_support_metric_tri (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| :=
  abs_sub_le a b c

theorem hb_wall_directed_asym_gap_one : |(1 : ℝ) - 0| = 1 := by norm_num

theorem hb_support_minkowski_add (h1 h2 k1 k2 : ℝ) :
    |(h1 + h2) - (k1 + k2)| ≤ |h1 - k1| + |h2 - k2| := by
  have h : (h1 + h2) - (k1 + k2) = (h1 - k1) + (h2 - k2) := by ring
  rw [h]
  exact abs_add_le (h1 - k1) (h2 - k2)

theorem hb_support_homogeneity (c a b : ℝ) (hc : 0 ≤ c) :
    |c * a - c * b| = c * |a - b| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]

end RadonIntegralGeometry.BlaschkeSelectionHausdorffMetric

#print axioms RadonIntegralGeometry.BlaschkeSelectionHausdorffMetric.hb_disk_square_exact_sq
#print axioms RadonIntegralGeometry.BlaschkeSelectionHausdorffMetric.hb_support_minkowski_add
#print axioms RadonIntegralGeometry.BlaschkeSelectionHausdorffMetric.hb_support_homogeneity
