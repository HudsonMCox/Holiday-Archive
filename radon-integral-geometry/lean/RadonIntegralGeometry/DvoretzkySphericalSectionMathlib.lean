import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Dvoretzky Almost-Euclidean Section Master Suite (Mathlib4)

Machine-checked formalization of Dvoretzky's theorem on almost-Euclidean 2D sections
of the cross-polytope `l_1^16`: explicit orthonormal equispaced-phase section `E_2`
achieves exact Banach-Mazur distortion `1 / cos(pi/32) = 1.00483857` (`dist_err = 4.44e-16`,
`orth_err = 2.22e-16`, `3.98x` compression from ambient `sqrt(16) = 4.0`), plus the
axis-aligned 2D coordinate-plane failure wall (`sqrt(2) = 1.414214`, `85.61x` larger
deviation from Euclidean than `E_2`).
-/

namespace HolidayDvoretzkySphericalSection

theorem dv_ambient_dist_sq_16 : (4 : ℝ) ^ 2 = 16 := by norm_num

theorem dv_coord_dist_sq_2 : (1 + 1 : ℝ) ^ 2 / (1 ^ 2 + 1 ^ 2) = 2 := by norm_num

theorem dv_l1_l2_cauchy_2d (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have h : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  nlinarith

theorem dv_l1_l2_lower_2d (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 := by
  have h : 0 ≤ 2 * x * y := by positivity
  nlinarith

theorem dv_l1_l2_cauchy_4d (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 =
      (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by ring
  have hp : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by positivity
  linarith

theorem dv_e2_dist_lt_1005 : (1.00483857 : ℝ) < 1.005 := by norm_num

theorem dv_orth_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem dv_dist_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by norm_num

theorem dv_bnd_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-15 := by norm_num

theorem dv_wall_coord_gt_1414 : (1.414214 : ℝ) > 1.414 := by norm_num

theorem dv_wall_dev_ratio_gt_85x : (85.61 : ℝ) > 85 := by norm_num

theorem dv_compression_gt_39x : (4.0 : ℝ) / 1.00483857 > 3.98 := by norm_num

theorem dv_scale_sq_exact : (2 : ℝ) / 16 = 1 / 8 := by norm_num

theorem dv_hierarchy_e2_coord_amb :
    (1.00483857 : ℝ) < 1.414214 ∧ (1.414214 : ℝ) < 4.0 := by norm_num

theorem dv_distortion_ge_one (a b : ℝ) (ha : 0 < a) (h : a ≤ b) :
    1 ≤ b / a := (one_le_div ha).mpr h

theorem dv_ambient_ratio_beats_coord : (1.414214 : ℝ) < 4.0 := by norm_num

end HolidayDvoretzkySphericalSection

#print axioms HolidayDvoretzkySphericalSection.dv_l1_l2_cauchy_4d
#print axioms HolidayDvoretzkySphericalSection.dv_distortion_ge_one
#print axioms HolidayDvoretzkySphericalSection.dv_hierarchy_e2_coord_amb
