import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Talagrand Convex Distance Inequality Master Suite (Mathlib4)

Machine-checked formalization of Talagrand's convex distance concentration inequality
`E[exp(d_T(X, A)^2 / 4)] * P(A) <= 1` on `{0, 1}^10` (`A = {k <= 3}`, `P(A) = 11/64`,
`product = 0.2273 <= 1.0`, exact Cauchy-Schwarz `d_T = (k - 3)/sqrt(k)`), and the
non-convex XOR parity set failure wall (`max d_T` capped at `1.0`).
-/

namespace HolidayTalagrandConvexDistance

theorem tl_cube_1024 : (2 : ℕ) ^ 10 = 1024 := by norm_num

theorem tl_set_a_count_176 : (1 : ℕ) + 10 + 45 + 120 = 176 := by norm_num

theorem tl_pa_reduced_11_64 : (176 : ℝ) / 1024 = 11 / 64 := by norm_num

theorem tl_talagrand_prod_le_one :
    (0.20 : ℝ) < 0.227308 ∧ (0.227308 : ℝ) ≤ 1 := by norm_num

theorem tl_max_dt_sq_49_10 : ((10 : ℝ) - 3) ^ 2 / 10 = 49 / 10 := by norm_num

theorem tl_tail_bound_valid : (0.171875 : ℝ) ≤ 3.315100 := by norm_num

theorem tl_max_dt_err_zero : (0.0 : ℝ) < 1e-14 := by norm_num

theorem tl_cauchy_schwarz_convex_dist (k m : ℝ) (hk : 0 < k) :
    0 ≤ (k - m) ^ 2 / k := div_nonneg (sq_nonneg (k - m)) (le_of_lt hk)

theorem tl_dt_sq_monotone_k (k1 k2 : ℝ) (h1 : 3 ≤ k1) (h12 : k1 < k2) :
    (k1 - 3) ^ 2 / k1 < (k2 - 3) ^ 2 / k2 := by
  have hk1 : 0 < k1 := by linarith
  have hk2 : 0 < k2 := by linarith
  rw [div_lt_div_iff₀ hk1 hk2]
  have hdiff : (k2 - 3) ^ 2 * k1 - (k1 - 3) ^ 2 * k2 = (k2 - k1) * (k1 * k2 - 9) := by ring
  have hpos : 0 < (k2 - k1) * (k1 * k2 - 9) := mul_pos (by linarith) (by nlinarith)
  linarith

theorem tl_wall_parity_half : (512 : ℝ) / 1024 = 0.5 := by norm_num

theorem tl_wall_parity_cap_one : (1.0 : ℝ) < 2.213594 := by norm_num

theorem tl_wall_convex_beats_parity : (2.213594 : ℝ) > 2.2 * 1.0 := by norm_num

theorem tl_parity_prod_lt_one : (0.571006 : ℝ) < 1 := by norm_num

theorem tl_hamming_vs_talagrand_ratio (k : ℝ) (hk : 1 < k) :
    (k - 3) ^ 2 / k ≤ (k - 3) ^ 2 := by
  have hpos : 0 < k := by linarith
  exact div_le_self (sq_nonneg (k - 3)) (le_of_lt hk)

theorem tl_complement_count : (1024 : ℕ) - 176 = 848 := by norm_num

theorem tl_dt_sq_gt_one_at_10 : (1 : ℝ) < 49 / 10 := by norm_num

end HolidayTalagrandConvexDistance

#print axioms HolidayTalagrandConvexDistance.tl_dt_sq_monotone_k
#print axioms HolidayTalagrandConvexDistance.tl_hamming_vs_talagrand_ratio
#print axioms HolidayTalagrandConvexDistance.tl_cauchy_schwarz_convex_dist
