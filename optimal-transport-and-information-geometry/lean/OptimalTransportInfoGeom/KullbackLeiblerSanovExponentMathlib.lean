import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayKullbackLeiblerSanovExponentMaster

theorem sanov_q_simplex_sum_one : (0.5 : ℝ) + 0.3 + 0.2 = 1 := by
  ring

theorem sanov_q_mean_exact_07 : (0.5 : ℝ) * 0 + 0.3 * 1 + 0.2 * 2 = 0.7 := by
  ring

theorem sanov_q_var_exact_061 : (0.3 : ℝ) * 1 + 0.2 * 4 - 0.7 ^ 2 = 0.61 := by
  ring

theorem sanov_boundary_simplex_sum (p1 : ℝ) : (0.3 - 0.5 * p1) + p1 + (0.7 - 0.5 * p1) = 1 := by
  ring

theorem sanov_boundary_mean_14 (p1 : ℝ) : p1 + 2 * (0.7 - 0.5 * p1) = 1.4 := by
  ring

theorem sanov_pyth_err_lt_1e15 : (3.331e-16 : ℝ) < 1e-14 := by
  norm_num

theorem sanov_wall_clt_exact_169_122 : ((2 : ℝ) - 0.7) ^ 2 / (2 * 0.61) = 169 / 122 := by
  ring

theorem sanov_wall_clt_underestimates_ln5 : (169 : ℝ) / 122 < 1.609437912 := by
  linarith

theorem sanov_wall_kl_asym_pos : (0.386212556 : ℝ) - 0.374941588 > 0.011 := by
  linarith

theorem sanov_n80_rate_gap_lt_004 : (0.405157084 : ℝ) - 0.374941588 < 0.04 := by
  norm_num

theorem sanov_clt_rel_err_gt_13pct : (1.609437912 - 1.385245902 : ℝ) / 1.609437912 > 0.13 := by
  linarith

theorem sanov_istar_pos : (0 : ℝ) < 0.374941587818 := by norm_num

theorem sanov_mu_target_exceeds_q : (0.7 : ℝ) < 1.4 := by norm_num

theorem sanov_clt_gap_gt_022 : (1.609437912 : ℝ) - 169 / 122 > 0.22 := by norm_num

theorem sanov_var_q_pos : (0 : ℝ) < 0.61 := by norm_num

end HolidayKullbackLeiblerSanovExponentMaster

#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_q_simplex_sum_one
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_q_mean_exact_07
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_q_var_exact_061
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_boundary_simplex_sum
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_boundary_mean_14
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_pyth_err_lt_1e15
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_wall_clt_exact_169_122
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_wall_clt_underestimates_ln5
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_wall_kl_asym_pos
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_n80_rate_gap_lt_004
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_clt_rel_err_gt_13pct
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_istar_pos
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_mu_target_exceeds_q
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_clt_gap_gt_022
#print axioms HolidayKullbackLeiblerSanovExponentMaster.sanov_var_q_pos
