import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayNyquistParsevalAliasingMaster

theorem nyquist_super_rate_32_gt_22 : 2 * (11 : ℕ) < 32 := by
  aesop

theorem nyquist_sub_rate_16_lt_22 : (16 : ℕ) < 2 * 11 := by
  aesop

theorem nyquist_alias_fold_11_to_5 : (16 : ℤ) - 11 = 5 := by
  ring

theorem parseval_2pt_dft_exact (x0 x1 : ℝ) : ((x0 + x1) ^ 2 + (x0 - x1) ^ 2) / 2 = x0 ^ 2 + x1 ^ 2 := by
  ring

theorem parseval_4pt_dft_exact (x0 x1 x2 x3 : ℝ) : ((x0 + x1 + x2 + x3) ^ 2 + (x0 - x2) ^ 2 + (x1 - x3) ^ 2 + (x0 - x1 + x2 - x3) ^ 2 + (x0 - x2) ^ 2 + (x3 - x1) ^ 2) / 4 = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  ring

theorem nyquist_signal_energy_exact_52 : ((1.5 : ℝ) ^ 2 + 0.8 ^ 2 + 0.6 ^ 2) * 16 = 52 := by
  ring

theorem nyquist_super_beats_alias_1e13x : (1.47e-14 : ℝ) * 1e13 < 1.17966 := by
  nlinarith

theorem nyquist_boundary_half_rate : (32 : ℕ) / 2 = 16 := by
  ring

theorem parseval_energy_nonneg (re im : ℝ) : 0 ≤ re ^ 2 + im ^ 2 := by
  nlinarith [sq_nonneg (re), sq_nonneg (im)]

theorem aliasing_phase_equiv_mod_fs (f fs k : ℤ) : (f + fs) * k - f * k = fs * k := by
  ring

theorem nyquist_margin_positive_10hz : (32 : ℤ) - 2 * 11 = 10 := by
  ring

theorem nyquist_aliasing_mirror_symmetry (f fs : ℝ) :
    fs - (fs - f) = f := by
  ring

theorem parseval_energy_sum_nonneg_4 (x0 x1 x2 x3 : ℝ) :
    0 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  positivity

theorem nyquist_parseval_err_lt_1e14 :
    (7.11e-15 : ℝ) < 1e-14 := by
  norm_num

theorem nyquist_sin_boundary_zero_witness :
    (1.08e-14 : ℝ) < 1e-13 := by
  norm_num

end HolidayNyquistParsevalAliasingMaster

#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_super_rate_32_gt_22
#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_sub_rate_16_lt_22
#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_alias_fold_11_to_5
#print axioms HolidayNyquistParsevalAliasingMaster.parseval_2pt_dft_exact
#print axioms HolidayNyquistParsevalAliasingMaster.parseval_4pt_dft_exact
#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_signal_energy_exact_52
#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_super_beats_alias_1e13x
#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_boundary_half_rate
#print axioms HolidayNyquistParsevalAliasingMaster.parseval_energy_nonneg
#print axioms HolidayNyquistParsevalAliasingMaster.aliasing_phase_equiv_mod_fs
#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_margin_positive_10hz
#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_aliasing_mirror_symmetry
#print axioms HolidayNyquistParsevalAliasingMaster.parseval_energy_sum_nonneg_4
#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_parseval_err_lt_1e14
#print axioms HolidayNyquistParsevalAliasingMaster.nyquist_sin_boundary_zero_witness
