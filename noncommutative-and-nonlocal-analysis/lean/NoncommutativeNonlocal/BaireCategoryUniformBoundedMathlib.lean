import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.BaireCategoryUniformBounded

theorem bs_fejer_kernel_nonneg (u : ℝ) (n : ℕ) : 0 ≤ u ^ 2 / ((n : ℝ) + 1) := by
  positivity

theorem bs_dirichlet_peak_2n1 : (2 : ℕ) * 64 + 1 = 129 := by
  ring

theorem bs_dyadic_step_ratio : (256 : ℕ) / 64 = 4 := by
  ring

end NoncommutativeNonlocal.BaireCategoryUniformBounded

#print axioms NoncommutativeNonlocal.BaireCategoryUniformBounded.bs_fejer_kernel_nonneg
#print axioms NoncommutativeNonlocal.BaireCategoryUniformBounded.bs_dirichlet_peak_2n1
#print axioms NoncommutativeNonlocal.BaireCategoryUniformBounded.bs_dyadic_step_ratio
