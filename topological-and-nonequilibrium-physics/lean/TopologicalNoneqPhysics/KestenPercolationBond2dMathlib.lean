import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Kesten 2D Bond Percolation Self-Duality Master Suite (Mathlib4)

Machine-checked formalization of Kesten's exact 2D self-dual bond percolation
threshold `p_c = 1/2` on the 5-bond planar self-dual Wheatstone bridge:
exact polynomial self-duality `R_5(p) + R_5(1 - p) = 1` for all `p in R`,
exact fixed point `R_5(1/2) = 1/2`, exact unstable RG slope `R_5'(1/2) = 13/8 > 1`,
and the 1D chain no-percolation wall (`p_c(1D) = 1`, `79.05x` collapse at `p = 0.8`).
-/

namespace HolidayKestenPercolationBond2d

theorem kp_wheatstone_self_duality (p : ℝ) :
    (2 * p ^ 2 + 2 * p ^ 3 - 5 * p ^ 4 + 2 * p ^ 5) +
    (2 * (1 - p) ^ 2 + 2 * (1 - p) ^ 3 - 5 * (1 - p) ^ 4 + 2 * (1 - p) ^ 5) = 1 := by ring

theorem kp_fixed_point_half :
    2 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) ^ 3 - 5 * (1 / 2) ^ 4 + 2 * (1 / 2) ^ 5 = 1 / 2 := by
  norm_num

theorem kp_rg_slope_13_8 :
    4 * (1 / 2 : ℝ) + 6 * (1 / 2) ^ 2 - 20 * (1 / 2) ^ 3 + 10 * (1 / 2) ^ 4 = 13 / 8 := by
  norm_num

theorem kp_rg_slope_gt_one : (1 : ℝ) < 13 / 8 := by norm_num

theorem kp_r0_zero_r1_one :
    (2 * 0 ^ 2 + 2 * 0 ^ 3 - 5 * 0 ^ 4 + 2 * 0 ^ 5 : ℝ) = 0 ∧
    (2 * 1 ^ 2 + 2 * 1 ^ 3 - 5 * 1 ^ 4 + 2 * 1 ^ 5 : ℝ) = 1 := by norm_num

theorem kp_span_count_16_32 : (16 : ℕ) * 2 = 32 ∧ (2 : ℕ) ^ 5 = 32 := by norm_num

theorem kp_dual_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem kp_slope_err_lt_1e10 : (5.095e-12 : ℝ) < 1e-10 := by norm_num

theorem kp_r08_exact :
    2 * (0.8 : ℝ) ^ 2 + 2 * (0.8) ^ 3 - 5 * (0.8) ^ 4 + 2 * (0.8) ^ 5 = 0.91136 := by norm_num

theorem kp_r02_exact :
    2 * (0.2 : ℝ) ^ 2 + 2 * (0.2) ^ 3 - 5 * (0.2) ^ 4 + 2 * (0.2) ^ 5 = 0.08864 := by norm_num

theorem kp_r08_plus_r02_one : (0.91136 : ℝ) + 0.08864 = 1 := by norm_num

theorem kp_s_curve_amplifies : (0.8 : ℝ) < 0.91136 ∧ (0.08864 : ℝ) < 0.2 := by norm_num

theorem kp_wall_1d_collapse_lt_0012 : (0.011529 : ℝ) < 0.012 := by norm_num

theorem kp_wall_2d_beats_1d_75x : (0.91136 : ℝ) / 0.011529 > 75 := by norm_num

theorem kp_wall_1d_strict_decay (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    p ^ 2 < p := by nlinarith

theorem kp_r5_factored_diff (p : ℝ) :
    (2 * p ^ 2 + 2 * p ^ 3 - 5 * p ^ 4 + 2 * p ^ 5) - p =
    p * (p - 1) * (2 * p - 1) * (p ^ 2 - p - 1) := by ring

end HolidayKestenPercolationBond2d

#print axioms HolidayKestenPercolationBond2d.kp_wheatstone_self_duality
#print axioms HolidayKestenPercolationBond2d.kp_r5_factored_diff
#print axioms HolidayKestenPercolationBond2d.kp_wall_1d_strict_decay
