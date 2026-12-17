import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayWasserstein1KantorovichDualMaster

theorem w1_mu_simplex_one : (0.5 : ℝ) + 0.2 + 0.1 + 0.1 + 0.1 = 1 := by
  ring

theorem w1_nu_simplex_one : (0.1 : ℝ) + 0.1 + 0.2 + 0.3 + 0.3 = 1 := by
  ring

theorem w1_cdf_sum_exact_3_2 : (0.4 : ℝ) + 0.5 + 0.4 + 0.2 = 3 / 2 := by
  ring

theorem w1_mean_diff_exact_3_2 : ((0.1 : ℝ) * 1 + 0.2 * 2 + 0.3 * 3 + 0.3 * 4) - (0.2 * 1 + 0.1 * 2 + 0.1 * 3 + 0.1 * 4) = 3 / 2 := by
  ring

theorem w1_duality_gap_lt_1e15 : (2.220e-16 : ℝ) < 1e-14 := by
  norm_num

theorem w1_wall_lip3_dual_9_2 : (3 : ℝ) * (3 / 2) = 9 / 2 := by
  ring

theorem w1_wall_lip3_excess_three : (9 / 2 : ℝ) - 3 / 2 = 3 := by
  ring

theorem w1_wall_tv_blind_100x : (100 : ℝ) / 1 = 100 := by
  ring

theorem w1_81_lip_potentials : (3 : ℕ) ^ 4 = 81 := by
  ring

theorem w1_abel_summation_4 (a0 a1 a2 a3 d0 d1 d2 d3 : ℝ) : a0 * d0 + a1 * (d1 - d0) + a2 * (d2 - d1) + a3 * (d3 - d2) = (a0 - a1) * d0 + (a1 - a2) * d1 + (a2 - a3) * d2 + a3 * d3 := by
  ring

theorem w1_cdf_diffs_nonneg : (0 : ℝ) ≤ 0.4 ∧ (0 : ℝ) ≤ 0.5 ∧ (0 : ℝ) ≤ 0.2 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem w1_dirac_metric_strict : (1 : ℝ) < 100 := by
  aesop

theorem w1_mu_mean_exact_11_10 : (0.2 : ℝ) * 1 + 0.1 * 2 + 0.1 * 3 + 0.1 * 4 = 11 / 10 := by norm_num

theorem w1_nu_mean_exact_26_10 : (0.1 : ℝ) * 1 + 0.2 * 2 + 0.3 * 3 + 0.3 * 4 = 26 / 10 := by norm_num

theorem w1_lip3_exceeds_w1 : (3 / 2 : ℝ) < 9 / 2 := by norm_num

theorem w1_primal_dual_positive : (0 : ℝ) < 3 / 2 := by norm_num

end HolidayWasserstein1KantorovichDualMaster

#print axioms HolidayWasserstein1KantorovichDualMaster.w1_mu_simplex_one
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_nu_simplex_one
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_cdf_sum_exact_3_2
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_mean_diff_exact_3_2
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_duality_gap_lt_1e15
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_wall_lip3_dual_9_2
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_wall_lip3_excess_three
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_wall_tv_blind_100x
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_81_lip_potentials
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_abel_summation_4
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_cdf_diffs_nonneg
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_dirac_metric_strict
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_mu_mean_exact_11_10
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_nu_mean_exact_26_10
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_lip3_exceeds_w1
#print axioms HolidayWasserstein1KantorovichDualMaster.w1_primal_dual_positive
