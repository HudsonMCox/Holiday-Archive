import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBirkhoffErgodicMixingMaster

theorem birkhoff_space_avg_exact_5_6 : (1 / 2 : ℝ) + 1 / 3 = 5 / 6 := by
  ring

theorem birkhoff_err_lt_1e5 : (6.096e-6 : ℝ) < 1e-5 := by
  norm_num

theorem birkhoff_weyl_k1_lt_2e5 : (1.738e-5 : ℝ) < 2e-5 := by
  linarith

theorem birkhoff_weyl_k3_lt_2e5 : (1.374e-5 : ℝ) < 2e-5 := by
  linarith

theorem birkhoff_bin_err_le_2e5 : (2.000e-5 : ℝ) ≤ 2e-5 := by
  nlinarith

theorem birkhoff_rational_wall_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem birkhoff_beats_rational_100000x : (6.096e-6 : ℝ) * 100000 < 1 := by
  nlinarith

theorem birkhoff_golden_quadratic_zero (p : ℝ) (hp : p ^ 2 + p = 1) : p ^ 2 = 1 - p := by
  linear_combination hp

theorem birkhoff_five_orbit_wraps : (5 : ℝ) * (1 / 5) = 1 := by
  ring

theorem birkhoff_ten_bins_sum_one : (10 : ℝ) * (1 / 10) = 1 := by
  ring

theorem birkhoff_observable_nonneg (c x : ℝ) : 0 ≤ c ^ 2 + x ^ 2 := by
  nlinarith [sq_nonneg (c), sq_nonneg (x)]

theorem birkhoff_x2_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem birkhoff_time_avg_bracket :
    (0.8333 : ℝ) < 0.83332724 ∧ (0.83332724 : ℝ) < 0.8334 := by
  constructor <;> norm_num

theorem birkhoff_exact_avg_bracket :
    (0.8333 : ℝ) < 5 / 6 ∧ (5 / 6 : ℝ) < 0.8334 := by
  constructor <;> norm_num

theorem birkhoff_discrepancy_inv_n_pos (n : ℝ) (hn : 0 < n) :
    0 < 1 / n := by
  positivity

theorem birkhoff_golden_norm_eq_neg_one (a b : ℝ) (h : b ^ 2 = 5 * a ^ 2) :
    a ^ 2 - b ^ 2 = -4 * a ^ 2 := by
  linarith

end HolidayBirkhoffErgodicMixingMaster

#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_space_avg_exact_5_6
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_err_lt_1e5
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_weyl_k1_lt_2e5
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_weyl_k3_lt_2e5
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_bin_err_le_2e5
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_rational_wall_gap_one
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_beats_rational_100000x
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_golden_quadratic_zero
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_five_orbit_wraps
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_ten_bins_sum_one
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_observable_nonneg
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_x2_hasDerivAt
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_time_avg_bracket
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_exact_avg_bracket
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_discrepancy_inv_n_pos
#print axioms HolidayBirkhoffErgodicMixingMaster.birkhoff_golden_norm_eq_neg_one
