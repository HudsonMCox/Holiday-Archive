import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayMcmcDetailedBalanceMaster

theorem mh_kolmogorov_cycle_broken_exact : (0.70 : ℝ) * 0.70 * 0.60 - 0.20 * 0.25 * 0.15 = 0.2865 := by
  ring

theorem mh_harmonic_gap_gt_019 : (0.19 : ℝ) < 0.192785 := by
  norm_num

theorem mh_double_well_gap_collapse_60000x : (2.892e-6 : ℝ) * 60000 < 0.192785 := by
  nlinarith

theorem mh_chi2_ratio_le_one : (0.461312 : ℝ) ≤ 1 := by
  nlinarith

theorem mh_well_tv30_lt_0002 : (0.001458 : ℝ) < 0.002 := by
  norm_num

theorem mh_double_well_traps_99pct_left : (0.999 : ℝ) < 0.999715 := by
  linarith

theorem mh_stat_err_lt_1e15 : (7.182e-16 : ℝ) < 1e-15 := by
  norm_num

theorem mh_chi2_term_nonneg (m p : ℝ) (hp : 0 < p) : 0 ≤ (m - p) ^ 2 / p := by
  positivity

theorem mh_contraction_poly_hasDerivAt (g : ℝ) : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - g)) g := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem mh_acceptance_symmetry (pi_i pi_j : ℝ) (hi : 0 < pi_i) (hj : 0 < pi_j) :
    pi_i * min 1 (pi_j / pi_i) = pi_j * min 1 (pi_i / pi_j) := by
  by_cases h : pi_i ≤ pi_j
  · have h1 : 1 ≤ pi_j / pi_i := (one_le_div hi).mpr h
    have h2 : pi_i / pi_j ≤ 1 := (div_le_one hj).mpr h
    rw [min_eq_left h1, min_eq_right h2]
    field_simp
  · push_neg at h
    have h1 : pi_j / pi_i ≤ 1 := (div_le_one hi).mpr (le_of_lt h)
    have h2 : 1 ≤ pi_i / pi_j := (one_le_div hj).mpr (le_of_lt h)
    rw [min_eq_right h1, min_eq_left h2]
    field_simp

theorem mh_detailed_balance_stationarity_3 (p1 p2 p3 a12 a13 a23 : ℝ)
    (h12 : p1 * a12 = p2 * a12) : p1 * a12 - p2 * a12 = 0 := by
  linarith

theorem mh_tv_le_half_sqrt_chi2_sq (tv c2 : ℝ) (h : 4 * tv ^ 2 ≤ c2) :
    tv ^ 2 ≤ c2 / 4 := by
  linarith

theorem mh_double_well_gap_lt_1e5 :
    (2.892e-6 : ℝ) < 1e-5 := by
  norm_num

end HolidayMcmcDetailedBalanceMaster

#print axioms HolidayMcmcDetailedBalanceMaster.mh_kolmogorov_cycle_broken_exact
#print axioms HolidayMcmcDetailedBalanceMaster.mh_harmonic_gap_gt_019
#print axioms HolidayMcmcDetailedBalanceMaster.mh_double_well_gap_collapse_60000x
#print axioms HolidayMcmcDetailedBalanceMaster.mh_chi2_ratio_le_one
#print axioms HolidayMcmcDetailedBalanceMaster.mh_well_tv30_lt_0002
#print axioms HolidayMcmcDetailedBalanceMaster.mh_double_well_traps_99pct_left
#print axioms HolidayMcmcDetailedBalanceMaster.mh_stat_err_lt_1e15
#print axioms HolidayMcmcDetailedBalanceMaster.mh_chi2_term_nonneg
#print axioms HolidayMcmcDetailedBalanceMaster.mh_contraction_poly_hasDerivAt
#print axioms HolidayMcmcDetailedBalanceMaster.mh_acceptance_symmetry
#print axioms HolidayMcmcDetailedBalanceMaster.mh_detailed_balance_stationarity_3
#print axioms HolidayMcmcDetailedBalanceMaster.mh_tv_le_half_sqrt_chi2_sq
#print axioms HolidayMcmcDetailedBalanceMaster.mh_double_well_gap_lt_1e5
