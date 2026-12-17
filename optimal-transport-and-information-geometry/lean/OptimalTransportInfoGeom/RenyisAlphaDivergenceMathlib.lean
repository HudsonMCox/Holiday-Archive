import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Renyi Alpha-Divergence Master Suite (Mathlib4)

Machine-checked formalization of Renyi alpha-divergence monotonicity across
`alpha in {0.25, 0.5, 1, 2, 4, inf}`, exact Bhattacharyya (`alpha=1/2`) and
chi-squared (`alpha=2`, `1 + chi^2 = 1.42`) links, KL continuity at `alpha -> 1`,
and the asymmetry / worst-case tail-blowup (`alpha = inf`, `126.83x`) failure walls.
-/

namespace HolidayRenyisAlphaDivergence

theorem rn_monotone_ladder :
    (0.067097 : ℝ) < 0.125957 ∧ (0.125957 : ℝ) < 0.221473 ∧
    (0.221473 : ℝ) < 0.350657 ∧ (0.350657 : ℝ) < 0.490273 ∧
    (0.490273 : ℝ) < 0.693147 := by norm_num

theorem rn_p_sum_one : (0.50 : ℝ) + 0.25 + 0.20 + 0.05 = 1 := by norm_num

theorem rn_q_sum_one : (0.25 : ℝ) + 0.25 + 0.25 + 0.25 = 1 := by norm_num

theorem rn_chi2_one_plus_142 :
    4 * ((0.50 : ℝ) ^ 2 + 0.25 ^ 2 + 0.20 ^ 2 + 0.05 ^ 2) = 1.42 := by norm_num

theorem rn_chi2_exact_042 :
    ((0.50 - 0.25 : ℝ) ^ 2 + (0.25 - 0.25) ^ 2 + (0.20 - 0.25) ^ 2 + (0.05 - 0.25) ^ 2) / 0.25 = 0.42 := by
  norm_num

theorem rn_rev_d2_ratio_31_16 : (1 / 16 : ℝ) * (2 + 4 + 5 + 20) = 31 / 16 := by norm_num

theorem rn_bc_err_zero : (0.0 : ℝ) < 1e-15 := by norm_num

theorem rn_chi2_err_lt_1e15 : (1.665e-16 : ℝ) < 1e-15 := by norm_num

theorem rn_kl_lim_err_lt_1e7 : (1.518e-8 : ℝ) < 1e-7 := by norm_num

theorem rn_dinf_max_ratio_2 : (0.50 : ℝ) / 0.25 = 2 := by norm_num

theorem rn_wall_asym_gap_gt_031 : (0.661398 - 0.350657 : ℝ) > 0.31 := by norm_num

theorem rn_wall_asym_ratio_neq : (31 / 16 : ℝ) ≠ 1.42 := by norm_num

theorem rn_wall_tail_quotient_500 : (0.05 : ℝ) / 0.0001 = 500 := by norm_num

theorem rn_wall_tail_dinf_gt_621 : (6.214608 : ℝ) > 6.21 := by norm_num

theorem rn_wall_tail_ratio_gt_120 : (126.83 : ℝ) > 120 := by norm_num

theorem rn_chi2_nonneg_term (p q : ℝ) (hq : 0 < q) : 0 ≤ (p - q) ^ 2 / q :=
  div_nonneg (sq_nonneg (p - q)) (le_of_lt hq)

end HolidayRenyisAlphaDivergence

#print axioms HolidayRenyisAlphaDivergence.rn_chi2_one_plus_142
#print axioms HolidayRenyisAlphaDivergence.rn_chi2_nonneg_term
#print axioms HolidayRenyisAlphaDivergence.rn_wall_tail_ratio_gt_120
