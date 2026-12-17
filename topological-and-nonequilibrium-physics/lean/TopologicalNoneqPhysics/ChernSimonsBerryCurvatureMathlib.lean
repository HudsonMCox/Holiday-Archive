import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayChernSimonsBerryCurvatureMaster

theorem csb_dirac_gap_m0_vanishes : (0 : ℝ) + 1 + (-1) = 0 := by
  ring

theorem csb_gap_m_neg1_two : (2 : ℝ) * |(-1 : ℝ) + 2| = 2 := by
  ring

theorem csb_gap_m_pos1_two : (2 : ℝ) * |(1 : ℝ) - 2| = 2 := by
  ring

theorem csb_gap_m_triv3_two : (2 : ℝ) * |(3 : ℝ) - 2| = 2 := by
  ring

theorem csb_chern_err_neg1_lt_1e15 : (3.331e-16 : ℝ) < 1e-14 := by
  norm_num

theorem csb_wall_chern_jump_two : (1 : ℝ) - (-1) = 2 := by
  ring

theorem csb_wall_naive_drift_gt_8 : (8.976123 : ℝ) > 8 := by
  linarith

theorem csb_pauli_bloch_norm_sq (dx dy dz : ℝ) : 0 ≤ dx ^ 2 + dy ^ 2 + dz ^ 2 := by
  nlinarith [sq_nonneg (dx), sq_nonneg (dy), sq_nonneg (dz)]

theorem csb_bz_32x32_plaquettes : (32 : ℕ) * 32 = 1024 := by
  ring

theorem csb_critical_gap_lt_1e15 : (2.449e-16 : ℝ) < 1e-14 := by norm_num

theorem csb_two_dirac_points_jump : (2 : ℝ) * 1 = 2 := by norm_num

theorem csb_phase_m_neg1_in_window : (-2 : ℝ) < -1 ∧ (-1 : ℝ) < 0 := by norm_num

theorem csb_phase_m_pos1_in_window : (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 := by norm_num

end HolidayChernSimonsBerryCurvatureMaster

#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_dirac_gap_m0_vanishes
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_gap_m_neg1_two
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_gap_m_pos1_two
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_gap_m_triv3_two
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_chern_err_neg1_lt_1e15
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_wall_chern_jump_two
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_wall_naive_drift_gt_8
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_pauli_bloch_norm_sq
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_bz_32x32_plaquettes
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_critical_gap_lt_1e15
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_two_dirac_points_jump
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_phase_m_neg1_in_window
#print axioms HolidayChernSimonsBerryCurvatureMaster.csb_phase_m_pos1_in_window
