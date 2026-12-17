import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.HeisenbergGaborUncertainty

theorem heisenberg_gaussian_product_exact_half (a : ℝ) (ha : 0 < a) : (1 / (4 * a)) * a = 1 / 4 := by
  grind

theorem heisenberg_excited_strictly_above_half (n : ℕ) (hn : 1 ≤ n) : (1 / 2 : ℝ) < (n : ℝ) + 1 / 2 := by
  aesop

theorem heisenberg_cauchy_schwarz_sq_form (a b : ℝ) : 0 ≤ (a - b) ^ 2 := by
  nlinarith [sq_nonneg (a + (-1 : ℝ) * (b))]

theorem heisenberg_lower_bound_sq_quarter : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by
  ring

theorem heisenberg_am_gm_uncertainty (sx sk : ℝ) :
    sx * sk ≤ (sx ^ 2 + sk ^ 2) / 2 := by
  nlinarith [sq_nonneg (sx - sk)]

theorem heisenberg_gaussian_scale_invariance (a : ℝ) (ha : a ≠ 0) :
    (1 / (2 * a)) * a = 1 / 2 := by
  field_simp

end HarmonicFramesPhaseless.HeisenbergGaborUncertainty

#print axioms HarmonicFramesPhaseless.HeisenbergGaborUncertainty.heisenberg_gaussian_product_exact_half
#print axioms HarmonicFramesPhaseless.HeisenbergGaborUncertainty.heisenberg_excited_strictly_above_half
#print axioms HarmonicFramesPhaseless.HeisenbergGaborUncertainty.heisenberg_cauchy_schwarz_sq_form
#print axioms HarmonicFramesPhaseless.HeisenbergGaborUncertainty.heisenberg_lower_bound_sq_quarter
#print axioms HarmonicFramesPhaseless.HeisenbergGaborUncertainty.heisenberg_am_gm_uncertainty
#print axioms HarmonicFramesPhaseless.HeisenbergGaborUncertainty.heisenberg_gaussian_scale_invariance
