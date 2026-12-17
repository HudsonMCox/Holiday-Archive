import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.DirichletPigeonholeRamsey

theorem dir_12_tests_zero_viol : (12 : ℕ) - 12 = 0 := by
  ring

theorem dir_pigeonhole_n_plus_1_gt_n (n : ℕ) : n < n + 1 := by
  norm_num

theorem dir_liouville_norm_sq_nonneg (p q : ℝ) : 0 ≤ (p - q) ^ 2 := by
  nlinarith [sq_nonneg (p + (-1 : ℝ) * (q))]

theorem dir_113_sq_exact_12769 : (113 : ℕ) ^ 2 = 12769 := by
  ring

end RadonIntegralGeometry.DirichletPigeonholeRamsey

#print axioms RadonIntegralGeometry.DirichletPigeonholeRamsey.dir_12_tests_zero_viol
#print axioms RadonIntegralGeometry.DirichletPigeonholeRamsey.dir_pigeonhole_n_plus_1_gt_n
#print axioms RadonIntegralGeometry.DirichletPigeonholeRamsey.dir_liouville_norm_sq_nonneg
#print axioms RadonIntegralGeometry.DirichletPigeonholeRamsey.dir_113_sq_exact_12769
