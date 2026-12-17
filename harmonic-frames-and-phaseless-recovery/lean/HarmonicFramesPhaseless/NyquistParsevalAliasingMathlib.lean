import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.NyquistParsevalAliasing

theorem nyquist_alias_fold_11_to_5 : (16 : ℤ) - 11 = 5 := by
  ring

theorem parseval_2pt_dft_exact (x0 x1 : ℝ) : ((x0 + x1) ^ 2 + (x0 - x1) ^ 2) / 2 = x0 ^ 2 + x1 ^ 2 := by
  ring

theorem parseval_4pt_dft_exact (x0 x1 x2 x3 : ℝ) : ((x0 + x1 + x2 + x3) ^ 2 + (x0 - x2) ^ 2 + (x1 - x3) ^ 2 + (x0 - x1 + x2 - x3) ^ 2 + (x0 - x2) ^ 2 + (x3 - x1) ^ 2) / 4 = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  ring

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

end HarmonicFramesPhaseless.NyquistParsevalAliasing

#print axioms HarmonicFramesPhaseless.NyquistParsevalAliasing.nyquist_alias_fold_11_to_5
#print axioms HarmonicFramesPhaseless.NyquistParsevalAliasing.parseval_2pt_dft_exact
#print axioms HarmonicFramesPhaseless.NyquistParsevalAliasing.parseval_4pt_dft_exact
#print axioms HarmonicFramesPhaseless.NyquistParsevalAliasing.nyquist_boundary_half_rate
#print axioms HarmonicFramesPhaseless.NyquistParsevalAliasing.parseval_energy_nonneg
#print axioms HarmonicFramesPhaseless.NyquistParsevalAliasing.aliasing_phase_equiv_mod_fs
#print axioms HarmonicFramesPhaseless.NyquistParsevalAliasing.nyquist_margin_positive_10hz
#print axioms HarmonicFramesPhaseless.NyquistParsevalAliasing.nyquist_aliasing_mirror_symmetry
#print axioms HarmonicFramesPhaseless.NyquistParsevalAliasing.parseval_energy_sum_nonneg_4
