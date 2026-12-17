import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.PaleyWienerSincSampling

theorem pw_parseval_exact_5_8 : (1 / 2 : ℝ) + (1 / 2) * (1 / 2) ^ 2 = 5 / 8 := by
  ring

theorem pw_wall_subnyquist_viol : (4 : ℝ) < 2 * 4 := by
  aesop

theorem pw_wall_alias_err_exact_two : (1 : ℝ) - (-1) = 2 := by
  ring

theorem pw_dirichlet_sum_one : ((1 : ℝ) + 2 * 4 + 1) / 10 = 1 := by
  ring

theorem pw_oversampling_ratio_5_3 : (10 : ℝ) / (2 * 3) = 5 / 3 := by
  ring

theorem pw_energy_nonneg (a b : ℝ) : 0 ≤ (1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 := by
  positivity

theorem pw_oversampling_gt_one : (1 : ℝ) < 5 / 3 := by norm_num

theorem pw_alias_midpoint_200pct : |(1 : ℝ) - (-1)| / 1 = 2 := by norm_num

theorem pw_nyquist_margin_four : (10 : ℝ) - 2 * 3 = 4 := by norm_num

end HarmonicFramesPhaseless.PaleyWienerSincSampling

#print axioms HarmonicFramesPhaseless.PaleyWienerSincSampling.pw_parseval_exact_5_8
#print axioms HarmonicFramesPhaseless.PaleyWienerSincSampling.pw_wall_subnyquist_viol
#print axioms HarmonicFramesPhaseless.PaleyWienerSincSampling.pw_wall_alias_err_exact_two
#print axioms HarmonicFramesPhaseless.PaleyWienerSincSampling.pw_dirichlet_sum_one
#print axioms HarmonicFramesPhaseless.PaleyWienerSincSampling.pw_oversampling_ratio_5_3
#print axioms HarmonicFramesPhaseless.PaleyWienerSincSampling.pw_energy_nonneg
#print axioms HarmonicFramesPhaseless.PaleyWienerSincSampling.pw_oversampling_gt_one
#print axioms HarmonicFramesPhaseless.PaleyWienerSincSampling.pw_alias_midpoint_200pct
#print axioms HarmonicFramesPhaseless.PaleyWienerSincSampling.pw_nyquist_margin_four
