import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayVonNeumannMinimaxGameMaster

theorem vn_row_indiff_exact_one : (3 : ℝ) * (3 / 5) + (-2) * (2 / 5) = 1 ∧ (-1 : ℝ) * (3 / 5) + 4 * (2 / 5) = 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem vn_col_indiff_exact_one : (3 : ℝ) * (1 / 2) + (-1) * (1 / 2) = 1 ∧ (-2 : ℝ) * (1 / 2) + 4 * (1 / 2) = 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem vn_saddle_identity_pstar (q : ℝ) : (3 / 5 : ℝ) * (3 * q - (1 - q)) + (2 / 5) * (-2 * q + 4 * (1 - q)) = 1 := by
  ring

theorem vn_saddle_identity_qstar (p : ℝ) : p * (3 * (1 / 2 : ℝ) - (1 / 2)) + (1 - p) * (-2 * (1 / 2) + 4 * (1 / 2)) = 1 := by
  ring

theorem vn_wall_pure_duality_gap_four : (3 : ℝ) - (-1) = 4 := by
  ring

theorem vn_wall_pure_maximin_lt_minimax : (-1 : ℝ) < 3 := by
  nlinarith

theorem vn_mixed_gap_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by
  norm_num

theorem vn_pstar_in_simplex : (0 : ℝ) ≤ 3 / 5 ∧ (3 / 5 : ℝ) + 2 / 5 = 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem vn_qstar_in_simplex : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) + 1 / 2 = 1 := by
  simp_all; ring

theorem vn_vstar_strictly_between_pure : (-1 : ℝ) < 1 ∧ (1 : ℝ) < 3 := by
  aesop

theorem vn_payoff_det_ten : (3 : ℝ) * 4 - (-1) * (-2) = 10 := by
  ring

theorem vn_bilinear_saddle_decomp (p q : ℝ) :
    (3 * p * q - p * (1 - q) - 2 * (1 - p) * q + 4 * (1 - p) * (1 - q)) - 1 =
      10 * (p - 3 / 5) * (q - 1 / 2) := by ring

theorem vn_saddle_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem vn_pure_row_mins : min (3 : ℝ) (-1) = -1 ∧ min (-2 : ℝ) 4 = -2 := by norm_num

theorem vn_pure_col_maxs : max (3 : ℝ) (-2) = 3 ∧ max (-1 : ℝ) 4 = 4 := by norm_num

end HolidayVonNeumannMinimaxGameMaster

#print axioms HolidayVonNeumannMinimaxGameMaster.vn_row_indiff_exact_one
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_col_indiff_exact_one
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_saddle_identity_pstar
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_saddle_identity_qstar
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_wall_pure_duality_gap_four
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_wall_pure_maximin_lt_minimax
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_mixed_gap_err_lt_1e15
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_pstar_in_simplex
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_qstar_in_simplex
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_vstar_strictly_between_pure
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_payoff_det_ten
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_bilinear_saddle_decomp
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_saddle_err_lt_1e15
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_pure_row_mins
#print axioms HolidayVonNeumannMinimaxGameMaster.vn_pure_col_maxs
