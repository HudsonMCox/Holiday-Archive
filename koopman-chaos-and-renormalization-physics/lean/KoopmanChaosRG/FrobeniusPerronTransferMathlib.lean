import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.FrobeniusPerronTransfer

theorem fp_logistic_map_le_one (x : ℝ) : 4 * x * (1 - x) ≤ 1 := by
  nlinarith [sq_nonneg (1 + (-2 : ℝ) * (x))]

theorem fp_logistic_max_at_half : (4 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 := by
  ring

theorem fp_arcsine_variance_one_eighth : (3 / 8 : ℝ) - (1 / 2) ^ 2 = 1 / 8 := by
  ring

theorem fp_logistic_symmetry (x : ℝ) : 4 * (1 - x) * (1 - (1 - x)) = 4 * x * (1 - x) := by
  ring

theorem fp_logistic_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 4 * t * (1 - t)) (4 - 8 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem fp_logistic_fixed_point_three_quarters : (4 : ℝ) * (3 / 4) * (1 - 3 / 4) = 3 / 4 := by
  ring

theorem fp_logistic_unit_interval (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ 4 * x * (1 - x) ∧ 4 * x * (1 - x) ≤ 1 := by
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (2 * x - 1)]

theorem fp_logistic_deriv_at_half_zero :
    (4 : ℝ) - 8 * (1 / 2) = 0 := by
  norm_num

end KoopmanChaosRG.FrobeniusPerronTransfer

#print axioms KoopmanChaosRG.FrobeniusPerronTransfer.fp_logistic_map_le_one
#print axioms KoopmanChaosRG.FrobeniusPerronTransfer.fp_logistic_max_at_half
#print axioms KoopmanChaosRG.FrobeniusPerronTransfer.fp_arcsine_variance_one_eighth
#print axioms KoopmanChaosRG.FrobeniusPerronTransfer.fp_logistic_symmetry
#print axioms KoopmanChaosRG.FrobeniusPerronTransfer.fp_logistic_hasDerivAt
#print axioms KoopmanChaosRG.FrobeniusPerronTransfer.fp_logistic_fixed_point_three_quarters
#print axioms KoopmanChaosRG.FrobeniusPerronTransfer.fp_logistic_unit_interval
#print axioms KoopmanChaosRG.FrobeniusPerronTransfer.fp_logistic_deriv_at_half_zero
