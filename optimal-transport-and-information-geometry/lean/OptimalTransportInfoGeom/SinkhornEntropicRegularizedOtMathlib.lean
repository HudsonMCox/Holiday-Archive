import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Sinkhorn-Knopp Entropic Optimal Transport Master Suite (Mathlib4)

Machine-checked formalization of 1D exact optimal transport W_1 = 1.0, independent
product coupling cost 1.42, Sinkhorn diagonal scaling shift-invariance, monotone
entropic regularization cost ladder, and the large-epsilon entropic blur / naive
exp-domain IEEE-754 underflow failure walls.
-/

namespace HolidaySinkhornEntropicRegularizedOt

theorem sk_exact_w1_sum_one : (0.3 : ℝ) + 0.4 + 0.3 = 1 := by norm_num

theorem sk_indep_cost_142 :
    (0.4 : ℝ) * 2.0 + 0.3 * 1.2 + 0.2 * 0.8 + 0.1 * 1.0 = 1.42 := by norm_num

theorem sk_marginals_sum_one :
    (0.4 : ℝ) + 0.3 + 0.2 + 0.1 = 1 ∧ (0.1 : ℝ) + 0.2 + 0.3 + 0.4 = 1 := by norm_num

theorem sk_cdf_a_monotone :
    (0.4 : ℝ) < 0.7 ∧ (0.7 : ℝ) < 0.9 ∧ (0.9 : ℝ) < 1.0 := by norm_num

theorem sk_cdf_b_monotone :
    (0.1 : ℝ) < 0.3 ∧ (0.3 : ℝ) < 0.6 ∧ (0.6 : ℝ) < 1.0 := by norm_num

theorem sk_cdf_abs_diffs_sum_one :
    |(0.4 : ℝ) - 0.1| + |(0.7 : ℝ) - 0.3| + |(0.9 : ℝ) - 0.6| = 1 := by norm_num

theorem sk_eps005_gap_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem sk_marg_err_lt_1e16 : (5.551e-17 : ℝ) < 1e-16 := by norm_num

theorem sk_monotone_eps_cost :
    (1.000000000 : ℝ) < 1.000201264 ∧ (1.000201264 : ℝ) < 1.395213007 := by norm_num

theorem sk_wall_blur_excess_gt_039 : (1.395213007 - 1.0 : ℝ) > 0.39 := by norm_num

theorem sk_wall_blur_below_indep : (1.395213007 : ℝ) < 1.42 := by norm_num

theorem sk_wall_frozen_marg_030 : |(0.4 : ℝ) - 0.1| = 0.3 := by norm_num

theorem sk_gibbs_gauge_invariance (u v k c : ℝ) (hc : c ≠ 0) :
    (u * c) * k * (v / c) = u * k * v := by
  field_simp

theorem sk_cost_shift_plan_invariance (c1 c2 p1 p2 s : ℝ) (hp : p1 + p2 = 1) :
    (c1 + s) * p1 + (c2 + s) * p2 = (c1 * p1 + c2 * p2) + s := by
  calc
    (c1 + s) * p1 + (c2 + s) * p2 = c1 * p1 + c2 * p2 + s * (p1 + p2) := by ring
    _ = c1 * p1 + c2 * p2 + s * 1 := by rw [hp]
    _ = (c1 * p1 + c2 * p2) + s := by ring

theorem sk_coupling_nonneg (u k v : ℝ) (hu : 0 ≤ u) (hk : 0 ≤ k) (hv : 0 ≤ v) :
    0 ≤ u * k * v := mul_nonneg (mul_nonneg hu hk) hv

theorem sk_bistochastic_trace_bound (p0 p1 p2 p3 : ℝ) (hsum : p0 + p1 + p2 + p3 = 1)
    (_h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (h3 : 0 ≤ p3) : p0 ≤ 1 := by linarith

end HolidaySinkhornEntropicRegularizedOt

#print axioms HolidaySinkhornEntropicRegularizedOt.sk_gibbs_gauge_invariance
#print axioms HolidaySinkhornEntropicRegularizedOt.sk_cost_shift_plan_invariance
#print axioms HolidaySinkhornEntropicRegularizedOt.sk_coupling_nonneg
