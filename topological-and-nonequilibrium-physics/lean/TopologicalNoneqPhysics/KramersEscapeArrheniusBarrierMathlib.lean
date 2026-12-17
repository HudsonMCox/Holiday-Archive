import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier

theorem kr_well_min_zero : (1 / 4 : ℝ) * ((-1 : ℝ) ^ 2 - 1) ^ 2 = 0 := by
  ring

theorem kr_saddle_barrier_quarter : (1 / 4 : ℝ) * ((0 : ℝ) ^ 2 - 1) ^ 2 = 1 / 4 := by
  ring

theorem kr_potential_nonneg (x : ℝ) : 0 ≤ (1 / 4 : ℝ) * (x ^ 2 - 1) ^ 2 := by
  positivity

theorem kr_potential_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * (t ^ 2 - 1) ^ 2) (x ^ 3 - x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kr_well_curv_two : (3 : ℝ) * (-1) ^ 2 - 1 = 2 := by
  ring

theorem kr_saddle_curv_neg_one : (3 : ℝ) * 0 ^ 2 - 1 = -1 := by
  ring

theorem kr_curv_prod_two : (2 : ℝ) * |-1| = 2 := by
  ring

theorem kr_wall_low_barrier_ratio_1_20 : (1 / 4 : ℝ) / 5 = 1 / 20 := by
  ring

theorem kr_even_symmetry (x : ℝ) : (1 / 4 : ℝ) * ((-x) ^ 2 - 1) ^ 2 = (1 / 4 : ℝ) * (x ^ 2 - 1) ^ 2 := by
  ring

end TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier

#print axioms TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier.kr_well_min_zero
#print axioms TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier.kr_saddle_barrier_quarter
#print axioms TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier.kr_potential_nonneg
#print axioms TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier.kr_potential_hasDerivAt
#print axioms TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier.kr_well_curv_two
#print axioms TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier.kr_saddle_curv_neg_one
#print axioms TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier.kr_curv_prod_two
#print axioms TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier.kr_wall_low_barrier_ratio_1_20
#print axioms TopologicalNoneqPhysics.KramersEscapeArrheniusBarrier.kr_even_symmetry
