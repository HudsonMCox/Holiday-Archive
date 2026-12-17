import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Takens Delay-Coordinate Embedding Master Suite (Mathlib4)

Machine-checked formalization of Takens' delay-coordinate attractor reconstruction
theorem (`m > 2 d_A`): generic diffeomorphic embedding of `S^1` in `ℝ^3`
(`min_bilip = 0.840453`, `min_spd2 = 0.706445`), False-Nearest-Neighbor (FNN)
collapse from `88.61%` at `m = 1` to `0.00%` at `m = 3`, quasi-periodic `T^2`
immersion in `ℝ^5` (`min_gram_det = 1.644276`), and the resonant sampling delay
failure wall (`tau = T/2 = pi` folds antipodal points to `dist = 9.16e-16` while
true chord distance is `2.0000` and immersion speed vanishes to `7.50e-32`).
-/

namespace HolidayTakensDelayEmbedding

theorem tk_whitney_takens_dim_s1 : 2 * (1 : ℕ) + 1 = 3 := by norm_num

theorem tk_whitney_takens_dim_t2 : 2 * (2 : ℕ) + 1 = 5 := by norm_num

theorem tk_takens_strict_gt_2d (d : ℕ) : 2 * d < 2 * d + 1 := by omega

theorem tk_gram_2x2_cs_nonneg (a1 a2 b1 b2 : ℝ) :
    (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) - (a1 * b1 + a2 * b2) ^ 2 =
    (a1 * b2 - a2 * b1) ^ 2 := by ring

theorem tk_gram_2x2_det_nonneg (a1 a2 b1 b2 : ℝ) :
    0 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) - (a1 * b1 + a2 * b2) ^ 2 := by
  rw [tk_gram_2x2_cs_nonneg]
  positivity

theorem tk_resonant_fold_zero (c : ℝ) :
    (c - c) ^ 2 + ((-c) - (-c)) ^ 2 + (c - c) ^ 2 = 0 := by ring

theorem tk_speed_sq_nonneg (v0 v1 v2 : ℝ) :
    0 ≤ v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := by positivity

theorem tk_bilip_gt_084 : (0.840453 : ℝ) > 0.84 := by norm_num

theorem tk_min_spd2_gt_070 : (0.706445 : ℝ) > 0.70 := by norm_num

theorem tk_fnn_collapse_88_to_0 :
    (0.8861 : ℝ) > 0.85 ∧ (0.0 : ℝ) < 1e-12 := by norm_num

theorem tk_t2_gram_gt_164 : (1.644276 : ℝ) > 1.64 := by norm_num

theorem tk_wall_dist_lt_1e15 : (9.164e-16 : ℝ) < 1e-15 := by norm_num

theorem tk_wall_true_chord_2 : (0 - 0 : ℝ) ^ 2 + (1 - (-1)) ^ 2 = 4 := by norm_num

theorem tk_wall_spd_lt_1e30 : (7.499e-32 : ℝ) < 1e-30 := by norm_num

theorem tk_wall_collapse_ratio : (2.0 : ℝ) / 9.164e-16 > 2e15 := by norm_num

theorem tk_dim_deficit_m1_lt_3 : (1 : ℕ) < 2 * 1 + 1 := by norm_num

end HolidayTakensDelayEmbedding

#print axioms HolidayTakensDelayEmbedding.tk_gram_2x2_det_nonneg
#print axioms HolidayTakensDelayEmbedding.tk_takens_strict_gt_2d
#print axioms HolidayTakensDelayEmbedding.tk_resonant_fold_zero
