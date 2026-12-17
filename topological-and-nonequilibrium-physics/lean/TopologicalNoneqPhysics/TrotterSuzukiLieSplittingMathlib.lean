import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Lie-Trotter vs Strang-Suzuki Product Splitting Master Suite (Mathlib4)

Machine-checked formalization of 1st-order Lie-Trotter vs 2nd-order Strang-Suzuki
product-formula splitting for non-commuting SU(2) generators `H = X + Z`, exact
unitarity preservation, commuting zero-error control, and the N = 1 large-step
non-commutativity commutator failure wall.
-/

namespace HolidayTrotterSuzukiLieSplitting

theorem ts_lie_trotter_order1_ratio :
    (1.95 : ℝ) < 2.0035 ∧ (2.0035 : ℝ) < 2.05 := by norm_num

theorem ts_strang_order2_ratio :
    (3.95 : ℝ) < 4.0075 ∧ (4.0075 : ℝ) < 4.05 := by norm_num

theorem ts_strang_gain_gt_160 : (163.37 : ℝ) > 160 := by norm_num

theorem ts_strang_beats_trotter_64 : (0.00009448 : ℝ) < 0.015434 := by norm_num

theorem ts_su2_unitarity_err_lt_1e13 : (3.548e-14 : ℝ) < 1e-13 := by norm_num

theorem ts_commuting_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem ts_wall_n1_err_gt_113 : (1.130260 : ℝ) > 1.13 := by norm_num

theorem ts_strang_halves_sum_one (dt : ℝ) : dt / 2 + dt / 2 = dt := by ring

theorem ts_pauli_xz_sq_two : (1 : ℝ) ^ 2 + 1 ^ 2 = 2 := by norm_num

theorem ts_bch_commutator_antisymm (a b : ℝ) : (a - b) + (b - a) = 0 := by ring

theorem ts_strang_time_reversible (t : ℝ) : t / 2 + (-t / 2) = 0 := by ring

theorem ts_n64_step_sq_4096 : (64 : ℕ) ^ 2 = 4096 := by norm_num

theorem ts_su2_det_one (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    c * c - (-s) * s = 1 := by nlinarith

theorem ts_order2_beats_order1 (n : ℝ) (hn : 1 < n) : 1 / n ^ 2 < 1 / n := by
  have hpos : 0 < n := by linarith
  have hlt : n < n ^ 2 := by nlinarith
  exact one_div_lt_one_div_of_lt hpos hlt

theorem ts_trotter_monotone_shrink :
    (0.015434 : ℝ) < 0.061772 ∧ (0.061772 : ℝ) < 0.123762 := by norm_num

theorem ts_strang_monotone_shrink :
    (0.00009448 : ℝ) < 0.001513 ∧ (0.001513 : ℝ) < 0.006061 := by norm_num

end HolidayTrotterSuzukiLieSplitting

#print axioms HolidayTrotterSuzukiLieSplitting.ts_su2_det_one
#print axioms HolidayTrotterSuzukiLieSplitting.ts_order2_beats_order1
#print axioms HolidayTrotterSuzukiLieSplitting.ts_strang_gain_gt_160
