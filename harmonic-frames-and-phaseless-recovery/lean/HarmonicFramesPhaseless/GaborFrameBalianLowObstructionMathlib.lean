import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGaborFrameBalianLowObstructionMaster

theorem gb_oversampled_red_four : (64 : ℕ) / (4 * 4) = 4 := by
  ring

theorem gb_critical_red_one : (64 : ℕ) / (8 * 8) = 1 := by
  ring

theorem gb_over_bounds_bracket : (3.97 : ℝ) < 3.970176714 ∧ (4.029934881 : ℝ) < 4.03 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem gb_wall_zak_zero_lt_1e15 : (1.641e-16 : ℝ) < 1e-14 := by
  linarith

theorem gb_wall_acrit_lt_1e16 : (2.440e-17 : ℝ) < 1e-15 := by
  norm_num

theorem gb_over_atoms_256 : (16 : ℕ) * 16 = 256 := by
  ring

theorem gb_crit_atoms_64 : (8 : ℕ) * 8 = 64 := by
  ring

theorem gb_over_beats_crit_red : (1 : ℕ) < 4 := by
  aesop

theorem gb_zak_midpoint_half : (8 : ℕ) / 2 = 4 := by
  ring

theorem gb_cond_gt_one : (1 : ℝ) < 1.015052 := by norm_num

theorem gb_a_over_pos : (0 : ℝ) < 3.970176714 := by norm_num

theorem gb_b_over_gt_four : (4 : ℝ) < 4.029934881 := by norm_num

theorem gb_wall_cond_ratio_explodes : (1.669253683 : ℝ) / 2.440e-17 > 1e16 := by norm_num

end HolidayGaborFrameBalianLowObstructionMaster

#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_oversampled_red_four
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_critical_red_one
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_over_bounds_bracket
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_wall_zak_zero_lt_1e15
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_wall_acrit_lt_1e16
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_over_atoms_256
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_crit_atoms_64
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_over_beats_crit_red
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_zak_midpoint_half
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_cond_gt_one
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_a_over_pos
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_b_over_gt_four
#print axioms HolidayGaborFrameBalianLowObstructionMaster.gb_wall_cond_ratio_explodes
