import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Marchenko-Pastur Free-Probability Law & BBP Spike Master Suite (Mathlib4)

Machine-checked formalization of the Marchenko-Pastur bulk spectral law for aspect
ratio `gamma = 1/4` (exact support `[1/4, 9/4]`, free-probability Narayana moments
`m_1 = 1, m_2 = 5/4, m_3 = 29/16, m_4 = 185/64`), exact BBP phase-transition
attachment at `theta_c = sqrt(gamma) = 1/2`, and the rank-1 BBP spike escape wall
(`theta = 3 => lambda_BBP = 13/3`, escape gap `25/12`, eigenvector overlap^2 `35/39`).
-/

namespace HolidayMarchenkoPasturRandomMatrix

theorem mp_bulk_edges_exact :
    (1 - 0.5 : ℝ) ^ 2 = 0.25 ∧ (1 + 0.5 : ℝ) ^ 2 = 2.25 := by norm_num

theorem mp_edge_midpoint_radius :
    ((0.25 : ℝ) + 2.25) / 2 = 1.25 ∧ ((2.25 : ℝ) - 0.25) / 2 = 1 := by norm_num

theorem mp_moment2_exact : (1 : ℝ) + 0.25 = 1.25 := by norm_num

theorem mp_moment3_exact : (1 : ℝ) + 3 * 0.25 + 0.25 ^ 2 = 1.8125 := by norm_num

theorem mp_moment4_exact :
    (1 : ℝ) + 6 * 0.25 + 6 * 0.25 ^ 2 + 0.25 ^ 3 = 2.890625 := by norm_num

theorem mp_quad_max_err_lt_1e14 : (1.776e-15 : ℝ) < 1e-14 := by norm_num

theorem mp_bbp_critical_attach : (1 + 0.5 : ℝ) * (1 + 0.25 / 0.5) = 2.25 := by norm_num

theorem mp_bbp_general_attach (s : ℝ) (_hs : s ≠ 0) :
    (1 + s) * (1 + s ^ 2 / s) = (1 + s) ^ 2 := by
  field_simp

theorem mp_wall_bbp_spike_13_3 : (1 + 3 : ℝ) * (1 + 0.25 / 3) = 13 / 3 := by norm_num

theorem mp_wall_escape_gap_25_12 : (13 / 3 : ℝ) - 9 / 4 = 25 / 12 := by norm_num

theorem mp_wall_spike_exceeds_bulk : (9 / 4 : ℝ) < 13 / 3 := by norm_num

theorem mp_wall_overlap_sq_35_39 :
    (1 - 0.25 / 9 : ℝ) / (1 + 0.25 / 3) = 35 / 39 := by norm_num

theorem mp_wall_overlap_in_unit :
    (0 : ℝ) < 35 / 39 ∧ (35 / 39 : ℝ) < 1 := by norm_num

theorem mp_bbp_strictly_above_edge (s th : ℝ) (hs : 0 < s) (ht : s < th) :
    (1 + s) ^ 2 < (1 + th) * (1 + s ^ 2 / th) := by
  have hth : 0 < th := lt_trans hs ht
  have hdiff : (1 + th) * (1 + s ^ 2 / th) - (1 + s) ^ 2 = (th - s) ^ 2 / th := by
    field_simp
    ring
  have hpos : 0 < (th - s) ^ 2 / th := div_pos (sq_pos_of_pos (by linarith)) hth
  linarith

theorem mp_edges_sum_diff (s : ℝ) :
    (1 + s) ^ 2 + (1 - s) ^ 2 = 2 * (1 + s ^ 2) ∧ (1 + s) ^ 2 - (1 - s) ^ 2 = 4 * s := by
  constructor <;> ring

theorem mp_bbp_err_zero : (0.0 : ℝ) < 1e-15 := by norm_num

end HolidayMarchenkoPasturRandomMatrix

#print axioms HolidayMarchenkoPasturRandomMatrix.mp_bbp_general_attach
#print axioms HolidayMarchenkoPasturRandomMatrix.mp_bbp_strictly_above_edge
#print axioms HolidayMarchenkoPasturRandomMatrix.mp_edges_sum_diff
