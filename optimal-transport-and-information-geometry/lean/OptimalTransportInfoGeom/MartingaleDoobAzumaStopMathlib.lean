import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayMartingaleDoobAzumaStopMaster

theorem mart_harmonic_win_prob (k N : ℝ) : ((k - 1) / N + (k + 1) / N) / 2 = k / N := by
  ring

theorem mart_absorption_time_recurrence (k N : ℝ) : 1 + ((k - 1) * (N - (k - 1)) + (k + 1) * (N - (k + 1))) / 2 = k * (N - k) := by
  ring

theorem mart_doob_ost_exact (k N : ℝ) (hN : N ≠ 0) : N * (k / N) + 0 * (1 - k / N) = k := by
  field_simp; ring

theorem mart_absorption_max_25 (k : ℝ) : k * (10 - k) ≤ 25 := by
  nlinarith [sq_nonneg (1 + ((-1 : ℝ) / 5) * (k))]

theorem mart_azuma_exponent_32 : (16 : ℝ) ^ 2 / (2 * 40) = 16 / 5 := by
  ring

theorem mart_azuma_dominates_exact : (0.016589003375 : ℝ) < 0.081524407957 := by
  norm_num

theorem mart_azuma_ratio_gt_49 : (4.9 : ℝ) < 4.9144 := by
  norm_num

theorem mart_wall_unbounded_ost_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem mart_wall_prob_hit_gt_099 : (0.99 : ℝ) < 0.992021353861 := by
  linarith

theorem mart_wall_exp_tau_gt_78 : (78 : ℝ) < 78.794440 := by
  linarith

theorem mart_absorption_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => x * (10 - x)) (10 - 2 * k) k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem mart_ost_err_lt_1e14 : (5.329e-15 : ℝ) < 1e-14 := by
  norm_num

theorem mart_absorption_complete_sq (k : ℝ) : 25 - k * (10 - k) = (k - 5) ^ 2 := by
  ring

theorem mart_gambler_p_err_lt_1e15 : (5.551e-16 : ℝ) < 1e-15 := by
  norm_num

theorem mart_gambler_t_err_lt_1e13 : (2.132e-14 : ℝ) < 1e-13 := by
  norm_num

theorem mart_azuma_strict_margin : (0.06 : ℝ) < 0.081524407957 - 0.016589003375 := by
  norm_num

end HolidayMartingaleDoobAzumaStopMaster

#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_harmonic_win_prob
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_absorption_time_recurrence
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_doob_ost_exact
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_absorption_max_25
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_azuma_exponent_32
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_azuma_dominates_exact
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_azuma_ratio_gt_49
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_wall_unbounded_ost_gap_one
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_wall_prob_hit_gt_099
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_wall_exp_tau_gt_78
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_absorption_hasDerivAt
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_ost_err_lt_1e14
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_absorption_complete_sq
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_gambler_p_err_lt_1e15
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_gambler_t_err_lt_1e13
#print axioms HolidayMartingaleDoobAzumaStopMaster.mart_azuma_strict_margin
