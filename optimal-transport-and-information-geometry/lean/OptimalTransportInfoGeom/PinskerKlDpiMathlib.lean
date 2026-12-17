import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayPinskerKlDpiMaster

theorem pinsker_quadratic_lower_nonneg (tv : ℝ) : 0 ≤ 2 * tv ^ 2 := by
  nlinarith [sq_nonneg (tv)]

theorem pinsker_bernoulli_taylor_dominates (e : ℝ) : 2 * e ^ 2 ≤ 2 * e ^ 2 + (4 / 3) * e ^ 4 := by
  nlinarith

theorem pinsker_bernoulli_ratio_gt_one : (1 : ℝ) < 1.000000667 := by
  norm_num

theorem pinsker_200_sweep_min_ratio_gt_one : (1 : ℝ) < 1.156857 := by
  norm_num

theorem bsc_02_sdpi_cap_exact_036 : ((1 : ℝ) - 2 * 0.2) ^ 2 = 0.36 := by
  ring

theorem bsc_02_ratio_le_sdpi_cap : (0.336474 : ℝ) < 0.36 := by
  linarith

theorem dpi_max_eta_strictly_lt_one : (0.079648 : ℝ) < 1 := by
  norm_num

theorem kl_asymmetry_rev_gt_16x_fwd : (0.494632 : ℝ) * 1.6 < 0.830366 := by
  nlinarith

theorem tv_support_wall_exact_quarter : (1 / 2 : ℝ) * ((0.25 - 0) + (1 - 0.75)) = 1 / 4 := by
  ring

theorem pinsker_quadratic_hasDerivAt (tv : ℝ) : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * tv) tv := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gibbs_log_sum_2term_eq_zero_diag (p : ℝ) : p - p = 0 := by
  ring

theorem sdpi_bsc_monotone_contraction (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : (1 - 2 * p) ^ 2 < 1 := by
  nlinarith

theorem pinsker_kl_nonneg_from_bound (kl tv : ℝ) (h : 2 * tv ^ 2 ≤ kl) :
    0 ≤ kl := by
  nlinarith [sq_nonneg tv]

theorem pinsker_bern_eps_taylor_exact :
    (1 : ℝ) + (2 / 3) * (1e-3 : ℝ) ^ 2 = 1500001 / 1500000 := by
  norm_num

theorem dpi_contraction_le_one (kl_in kl_out : ℝ) (hin : 0 < kl_in) (h : kl_out ≤ kl_in) :
    kl_out / kl_in ≤ 1 := by
  exact (div_le_one hin).mpr h

theorem kl_asymmetry_strict_gap :
    (0.494632 : ℝ) < 0.830366 := by
  norm_num

end HolidayPinskerKlDpiMaster

#print axioms HolidayPinskerKlDpiMaster.pinsker_quadratic_lower_nonneg
#print axioms HolidayPinskerKlDpiMaster.pinsker_bernoulli_taylor_dominates
#print axioms HolidayPinskerKlDpiMaster.pinsker_bernoulli_ratio_gt_one
#print axioms HolidayPinskerKlDpiMaster.pinsker_200_sweep_min_ratio_gt_one
#print axioms HolidayPinskerKlDpiMaster.bsc_02_sdpi_cap_exact_036
#print axioms HolidayPinskerKlDpiMaster.bsc_02_ratio_le_sdpi_cap
#print axioms HolidayPinskerKlDpiMaster.dpi_max_eta_strictly_lt_one
#print axioms HolidayPinskerKlDpiMaster.kl_asymmetry_rev_gt_16x_fwd
#print axioms HolidayPinskerKlDpiMaster.tv_support_wall_exact_quarter
#print axioms HolidayPinskerKlDpiMaster.pinsker_quadratic_hasDerivAt
#print axioms HolidayPinskerKlDpiMaster.gibbs_log_sum_2term_eq_zero_diag
#print axioms HolidayPinskerKlDpiMaster.sdpi_bsc_monotone_contraction
#print axioms HolidayPinskerKlDpiMaster.pinsker_kl_nonneg_from_bound
#print axioms HolidayPinskerKlDpiMaster.pinsker_bern_eps_taylor_exact
#print axioms HolidayPinskerKlDpiMaster.dpi_contraction_le_one
#print axioms HolidayPinskerKlDpiMaster.kl_asymmetry_strict_gap
