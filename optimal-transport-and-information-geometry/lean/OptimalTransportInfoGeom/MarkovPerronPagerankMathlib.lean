import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.MarkovPerronPagerank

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

theorem periodic_2cycle_no_spectral_gap : (1 : ℝ) - 1 = 0 := by
  ring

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

end OptimalTransportInfoGeom.MarkovPerronPagerank

#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.dobrushin_contraction_strict_lt_one
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.ehrenfest_binomial_stationary_sum_one
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.ehrenfest_detailed_balance_0_1
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.ehrenfest_detailed_balance_1_2
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.pagerank_row_sum_preserved
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.periodic_2cycle_eigenvalue_neg_one_sq
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.stochastic_convex_comb_preserves_sum
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.reversible_implies_stationary_2state
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.periodic_2cycle_no_spectral_gap
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.ehrenfest_detailed_balance_2_3
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.ehrenfest_detailed_balance_3_4
#print axioms OptimalTransportInfoGeom.MarkovPerronPagerank.pagerank_teleport_entry_pos
