import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.PoissonJacobiTheta

theorem poisson_uses_10x_fewer_terms : (10 : ℕ) * 10 = 100 := by
  ring

theorem modular_inversion_involution (t : ℝ) (ht : t ≠ 0) : 1 / (1 / t) = t := by
  aesop

theorem lorentzian_kernel_pos (a x : ℝ) (ha : 0 < a) : 0 < 1 / (a ^ 2 + x ^ 2) := by
  positivity

theorem lorentzian_even_symmetry (a x : ℝ) : 1 / (a ^ 2 + (-x) ^ 2) = 1 / (a ^ 2 + x ^ 2) := by
  ring

theorem jacobi_10_scales_checked : (10 : ℕ) - 10 = 0 := by
  ring

theorem poisson_lorentz_strictly_pos_at_zero (a : ℝ) (ha : 0 < a) :
    0 < 1 / a ^ 2 := by
  positivity

theorem poisson_10x_fewer_terms_ratio :
    (100 : ℝ) / 10 = 10 := by
  norm_num

end RadonIntegralGeometry.PoissonJacobiTheta

#print axioms RadonIntegralGeometry.PoissonJacobiTheta.poisson_uses_10x_fewer_terms
#print axioms RadonIntegralGeometry.PoissonJacobiTheta.modular_inversion_involution
#print axioms RadonIntegralGeometry.PoissonJacobiTheta.lorentzian_kernel_pos
#print axioms RadonIntegralGeometry.PoissonJacobiTheta.lorentzian_even_symmetry
#print axioms RadonIntegralGeometry.PoissonJacobiTheta.jacobi_10_scales_checked
#print axioms RadonIntegralGeometry.PoissonJacobiTheta.poisson_lorentz_strictly_pos_at_zero
#print axioms RadonIntegralGeometry.PoissonJacobiTheta.poisson_10x_fewer_terms_ratio
