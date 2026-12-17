import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.DuffingHomoclinicMelnikov

theorem dm_ham_saddle_zero : (1 / 2 : ℝ) * 0 ^ 2 - (1 / 2) * 0 ^ 2 + (1 / 4) * 0 ^ 4 = 0 := by
  ring

theorem dm_ham_well_neg_quarter : (1 / 2 : ℝ) * 0 ^ 2 - (1 / 2) * 1 ^ 2 + (1 / 4) * 1 ^ 4 = -1 / 4 := by
  ring

theorem dm_separatrix_apex_zero : -(1 / 2 : ℝ) * 2 + (1 / 4) * 2 ^ 2 = 0 := by
  ring

theorem dm_pot_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2 + (1 / 4) * t ^ 4) (-x + x ^ 3) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem dm_damp_term_neg_2_3 : -(4 / 3 : ℝ) * (1 / 2) = -2 / 3 := by
  ring

theorem dm_double_well_sym (x : ℝ) : -(1 / 2 : ℝ) * (-x) ^ 2 + (1 / 4) * (-x) ^ 4 = -(1 / 2) * x ^ 2 + (1 / 4) * x ^ 4 := by ring

end KoopmanChaosRG.DuffingHomoclinicMelnikov

#print axioms KoopmanChaosRG.DuffingHomoclinicMelnikov.dm_ham_saddle_zero
#print axioms KoopmanChaosRG.DuffingHomoclinicMelnikov.dm_ham_well_neg_quarter
#print axioms KoopmanChaosRG.DuffingHomoclinicMelnikov.dm_separatrix_apex_zero
#print axioms KoopmanChaosRG.DuffingHomoclinicMelnikov.dm_pot_hasDerivAt
#print axioms KoopmanChaosRG.DuffingHomoclinicMelnikov.dm_damp_term_neg_2_3
#print axioms KoopmanChaosRG.DuffingHomoclinicMelnikov.dm_double_well_sym
