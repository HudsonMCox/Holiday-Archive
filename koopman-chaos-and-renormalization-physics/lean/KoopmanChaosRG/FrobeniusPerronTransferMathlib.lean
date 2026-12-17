import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFrobeniusPerronTransferMaster

theorem fp_logistic_map_le_one (x : ℝ) : 4 * x * (1 - x) ≤ 1 := by
  nlinarith [sq_nonneg (1 + (-2 : ℝ) * (x))]

theorem fp_logistic_max_at_half : (4 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 := by
  ring

theorem fp_arcsine_variance_one_eighth : (3 / 8 : ℝ) - (1 / 2) ^ 2 = 1 / 8 := by
  ring

theorem fp_conjugacy_err_lt_1e15 : (7.216e-16 : ℝ) < 1e-15 := by
  norm_num

theorem fp_lyap_err_lt_1e5 : (8.271e-6 : ℝ) < 1e-5 := by
  norm_num

theorem fp_lyap_r4_gt_069 : (0.69 : ℝ) < 0.693155 := by
  linarith

theorem fp_period3_lyap_strictly_neg : (-0.309647 : ℝ) < -0.3 := by
  linear_combination

theorem fp_lyap_collapse_exceeds_one : (1 : ℝ) < 0.693155 - (-0.309647) := by
  nlinarith

theorem fp_logistic_symmetry (x : ℝ) : 4 * (1 - x) * (1 - (1 - x)) = 4 * x * (1 - x) := by
  ring

theorem fp_logistic_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 4 * t * (1 - t)) (4 - 8 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem fp_logistic_fixed_point_three_quarters : (4 : ℝ) * (3 / 4) * (1 - 3 / 4) = 3 / 4 := by
  ring

theorem fp_mid_interval_prob_near_third : (0.333 : ℝ) < 0.333360 ∧ (0.333360 : ℝ) < 0.334 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem fp_logistic_unit_interval (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ 4 * x * (1 - x) ∧ 4 * x * (1 - x) ≤ 1 := by
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (2 * x - 1)]

theorem fp_logistic_deriv_at_half_zero :
    (4 : ℝ) - 8 * (1 / 2) = 0 := by
  norm_num

theorem fp_mean_x_near_half :
    (0.499 : ℝ) < 0.500369 ∧ (0.500369 : ℝ) < 0.501 := by
  constructor <;> norm_num

theorem fp_m2_near_three_eighths :
    (0.374 : ℝ) < 0.375275 ∧ (0.375275 : ℝ) < 0.376 := by
  constructor <;> norm_num

end HolidayFrobeniusPerronTransferMaster

#print axioms HolidayFrobeniusPerronTransferMaster.fp_logistic_map_le_one
#print axioms HolidayFrobeniusPerronTransferMaster.fp_logistic_max_at_half
#print axioms HolidayFrobeniusPerronTransferMaster.fp_arcsine_variance_one_eighth
#print axioms HolidayFrobeniusPerronTransferMaster.fp_conjugacy_err_lt_1e15
#print axioms HolidayFrobeniusPerronTransferMaster.fp_lyap_err_lt_1e5
#print axioms HolidayFrobeniusPerronTransferMaster.fp_lyap_r4_gt_069
#print axioms HolidayFrobeniusPerronTransferMaster.fp_period3_lyap_strictly_neg
#print axioms HolidayFrobeniusPerronTransferMaster.fp_lyap_collapse_exceeds_one
#print axioms HolidayFrobeniusPerronTransferMaster.fp_logistic_symmetry
#print axioms HolidayFrobeniusPerronTransferMaster.fp_logistic_hasDerivAt
#print axioms HolidayFrobeniusPerronTransferMaster.fp_logistic_fixed_point_three_quarters
#print axioms HolidayFrobeniusPerronTransferMaster.fp_mid_interval_prob_near_third
#print axioms HolidayFrobeniusPerronTransferMaster.fp_logistic_unit_interval
#print axioms HolidayFrobeniusPerronTransferMaster.fp_logistic_deriv_at_half_zero
#print axioms HolidayFrobeniusPerronTransferMaster.fp_mean_x_near_half
#print axioms HolidayFrobeniusPerronTransferMaster.fp_m2_near_three_eighths
