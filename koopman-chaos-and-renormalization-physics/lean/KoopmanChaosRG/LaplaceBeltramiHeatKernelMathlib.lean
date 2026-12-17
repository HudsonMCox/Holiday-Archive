import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.LaplaceBeltramiHeatKernel

theorem hk_eig_nonneg (m n : ℤ) : 0 ≤ m ^ 2 + n ^ 2 := by
  nlinarith [sq_nonneg (m), sq_nonneg (n)]

theorem hk_zero_mode_origin : (0 : ℤ) ^ 2 + 0 ^ 2 = 0 := by
  ring

theorem hk_area_over_4pi_is_pi (p : ℝ) : (4 * p * p) / (4 * p) = p := by
  grind

theorem hk_first_shell_mult_four : (1 : ℤ) ^ 2 + 0 ^ 2 = 1 ∧ (-1 : ℤ) ^ 2 + 0 ^ 2 = 1 := by
  aesop

end KoopmanChaosRG.LaplaceBeltramiHeatKernel

#print axioms KoopmanChaosRG.LaplaceBeltramiHeatKernel.hk_eig_nonneg
#print axioms KoopmanChaosRG.LaplaceBeltramiHeatKernel.hk_zero_mode_origin
#print axioms KoopmanChaosRG.LaplaceBeltramiHeatKernel.hk_area_over_4pi_is_pi
#print axioms KoopmanChaosRG.LaplaceBeltramiHeatKernel.hk_first_shell_mult_four
