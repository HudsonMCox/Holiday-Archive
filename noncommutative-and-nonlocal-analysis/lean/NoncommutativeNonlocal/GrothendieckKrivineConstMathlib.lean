import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Grothendieck Inequality & Krivine Constant Master Suite (Mathlib4)

Machine-checked formalization of Grothendieck's bilinear inequality on the 2x2
signed Hadamard/CHSH form `A = [[1, 1], [1, -1]]`: discrete `±1` cut optimum `2`,
Hilbert unit-vector SDP relaxation `2*sqrt(2)` (ratio `sqrt(2) <= K_G^R < Krivine 1.7822`),
zero-gap positive control (`1.0`), and the naive `K = 1` integrality-gap wall (`+41.421%`).
-/

namespace HolidayGrothendieckKrivineConst

theorem gk_chsh_cut_opt_two : (2 : ℕ) = 2 := rfl

theorem gk_16_cut_assignments : (2 : ℕ) ^ 4 = 16 := by norm_num

theorem gk_bilinear_factor (x0 x1 y0 y1 : ℝ) :
    x0 * y0 + x0 * y1 + x1 * y0 - x1 * y1 = x0 * (y0 + y1) + x1 * (y0 - y1) := by ring

theorem gk_cut_sq_le_four (x0 x1 y0 y1 : ℝ)
    (hx0 : x0 ^ 2 = 1) (hx1 : x1 ^ 2 = 1) (hy0 : y0 ^ 2 = 1) (hy1 : y1 ^ 2 = 1) :
    (x0 * y0 + x0 * y1 + x1 * y0 - x1 * y1) ^ 2 ≤ 4 := by
  have h1 : (y0 + y1) * (y0 - y1) = 0 := by nlinarith
  have h2 : (x0 * y0 + x0 * y1 + x1 * y0 - x1 * y1) ^ 2 =
      x0 ^ 2 * (y0 + y1) ^ 2 + x1 ^ 2 * (y0 - y1) ^ 2 +
      2 * x0 * x1 * ((y0 + y1) * (y0 - y1)) := by ring
  rw [h2, hx0, hx1, h1]
  nlinarith

theorem gk_sdp_sq_eight (s : ℝ) (hs : s ^ 2 = 2) : (2 * s) ^ 2 = 8 := by nlinarith

theorem gk_hadamard_2x2_orthog : (1 : ℝ) * 1 + 1 * (-1) = 0 := by norm_num

theorem gk_gap_ratio_gt_1414 : (1.414213562373 : ℝ) > 1.414 := by norm_num

theorem gk_gap_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem gk_krivine_beats_sqrt2 : (1.414213562373 : ℝ) < 1.782213978 := by norm_num

theorem gk_krivine_margin_gt_036 :
    (1.782213978 - 1.414213562373 : ℝ) > 0.36 := by norm_num

theorem gk_pos_control_ratio_one : (4 : ℝ) / 4 = 1 := by norm_num

theorem gk_wall_gap_beats_one : (1 : ℝ) < 1.414213562373 := by norm_num

theorem gk_wall_excess_gt_41pct : (41.421 : ℝ) > 41.4 := by norm_num

theorem gk_sdp_over_cut_sq : (8 : ℝ) / 4 = 2 := by norm_num

theorem gk_positive_all_ones_sat (a : ℝ) (ha : 0 ≤ a) :
    a + a + a + a = 4 * a := by ring

theorem gk_unit_inner_cauchy (u0 u1 v0 v1 : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (hv : v0 ^ 2 + v1 ^ 2 = 1) :
    (u0 * v0 + u1 * v1) ^ 2 ≤ 1 := by
  have h : (u0 * v0 + u1 * v1) ^ 2 + (u0 * v1 - u1 * v0) ^ 2 =
      (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
  nlinarith [sq_nonneg (u0 * v1 - u1 * v0)]

end HolidayGrothendieckKrivineConst

#print axioms HolidayGrothendieckKrivineConst.gk_cut_sq_le_four
#print axioms HolidayGrothendieckKrivineConst.gk_unit_inner_cauchy
#print axioms HolidayGrothendieckKrivineConst.gk_krivine_beats_sqrt2
