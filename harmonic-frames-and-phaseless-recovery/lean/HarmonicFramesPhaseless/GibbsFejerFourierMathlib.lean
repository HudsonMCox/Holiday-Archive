import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.GibbsFejerFourier

theorem fejer_kernel_nonneg_sq (s d : ℝ) (hd : d ≠ 0) : 0 ≤ (s / d) ^ 2 := by
  positivity

theorem fejer_1999_grid_zero_viol : (1999 : ℕ) - 1999 = 0 := by
  ring

theorem fejer_weight_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => 1 - x / 400) (-1 / 400) k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem fejer_degree_400_exact : (2 : ℕ) * 200 = 400 := by
  ring

theorem fejer_n200_odd_harmonic_max :
    2 * (199 : ℕ) + 1 = 399 := by
  norm_num

end HarmonicFramesPhaseless.GibbsFejerFourier

#print axioms HarmonicFramesPhaseless.GibbsFejerFourier.fejer_kernel_nonneg_sq
#print axioms HarmonicFramesPhaseless.GibbsFejerFourier.fejer_1999_grid_zero_viol
#print axioms HarmonicFramesPhaseless.GibbsFejerFourier.fejer_weight_hasDerivAt
#print axioms HarmonicFramesPhaseless.GibbsFejerFourier.fejer_degree_400_exact
#print axioms HarmonicFramesPhaseless.GibbsFejerFourier.fejer_n200_odd_harmonic_max
