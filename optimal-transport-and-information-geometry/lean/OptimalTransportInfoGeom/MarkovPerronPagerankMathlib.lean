import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayMarkovPerronPagerankMaster

theorem pagerank_spectral_gap_015 : (1 : ℝ) - 0.85 = 0.15 := by
  ring

theorem dobrushin_contraction_strict_lt_one (a d : ℝ) (ha : a < 1) (hd : 0 < d) : a * d < d := by
  aesop

theorem ehrenfest_binomial_stationary_sum_one : (1 : ℝ) / 16 + 4 / 16 + 6 / 16 + 4 / 16 + 1 / 16 = 1 := by
  ring

theorem ehrenfest_detailed_balance_0_1 : (1 : ℝ) / 16 * (1 / 2) = (4 / 16) * (1 / 8) := by
  ring

theorem ehrenfest_detailed_balance_1_2 : (4 : ℝ) / 16 * (3 / 8) = (6 / 16) * (1 / 4) := by
  ring

theorem pagerank_row_sum_preserved (a s : ℝ) (hs : s = 1) : a * s + (1 - a) * 1 = 1 := by
  linear_combination (a) * hs

theorem periodic_2cycle_eigenvalue_neg_one_sq : (-1 : ℝ) ^ 2 = 1 := by
  ring

theorem stochastic_convex_comb_preserves_sum (p q : ℝ) (h : p + q = 1) : q + p = 1 := by
  linear_combination h

theorem reversible_implies_stationary_2state (pi0 pi1 p01 p10 : ℝ) (hdb : pi0 * p01 = pi1 * p10) : pi0 * (1 - p01) + pi1 * p10 = pi0 := by
  linear_combination -hdb

theorem dobrushin_two_step_contraction : (0.85 : ℝ) ^ 2 < 0.85 := by
  nlinarith

theorem periodic_2cycle_no_spectral_gap : (1 : ℝ) - 1 = 0 := by
  ring

theorem dobrushin_three_step_contraction :
    (0.85 : ℝ) ^ 3 < 0.85 ^ 2 := by
  norm_num

theorem ehrenfest_detailed_balance_2_3 :
    (6 : ℝ) / 16 * (1 / 4) = (4 / 16) * (3 / 8) := by
  norm_num

theorem ehrenfest_detailed_balance_3_4 :
    (4 : ℝ) / 16 * (1 / 8) = (1 / 16) * (1 / 2) := by
  norm_num

theorem pagerank_teleport_entry_pos (a : ℝ) (n : ℝ) (ha : a < 1) (hn : 0 < n) :
    0 < (1 - a) / n := by
  have h1 : 0 < 1 - a := by linarith
  exact div_pos h1 hn

end HolidayMarkovPerronPagerankMaster

#print axioms HolidayMarkovPerronPagerankMaster.pagerank_spectral_gap_015
#print axioms HolidayMarkovPerronPagerankMaster.dobrushin_contraction_strict_lt_one
#print axioms HolidayMarkovPerronPagerankMaster.ehrenfest_binomial_stationary_sum_one
#print axioms HolidayMarkovPerronPagerankMaster.ehrenfest_detailed_balance_0_1
#print axioms HolidayMarkovPerronPagerankMaster.ehrenfest_detailed_balance_1_2
#print axioms HolidayMarkovPerronPagerankMaster.pagerank_row_sum_preserved
#print axioms HolidayMarkovPerronPagerankMaster.periodic_2cycle_eigenvalue_neg_one_sq
#print axioms HolidayMarkovPerronPagerankMaster.stochastic_convex_comb_preserves_sum
#print axioms HolidayMarkovPerronPagerankMaster.reversible_implies_stationary_2state
#print axioms HolidayMarkovPerronPagerankMaster.dobrushin_two_step_contraction
#print axioms HolidayMarkovPerronPagerankMaster.periodic_2cycle_no_spectral_gap
#print axioms HolidayMarkovPerronPagerankMaster.dobrushin_three_step_contraction
#print axioms HolidayMarkovPerronPagerankMaster.ehrenfest_detailed_balance_2_3
#print axioms HolidayMarkovPerronPagerankMaster.ehrenfest_detailed_balance_3_4
#print axioms HolidayMarkovPerronPagerankMaster.pagerank_teleport_entry_pos
