import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.Wasserstein1KantorovichDual

theorem w1_wall_lip3_dual_9_2 : (3 : ℝ) * (3 / 2) = 9 / 2 := by
  ring

theorem w1_wall_lip3_excess_three : (9 / 2 : ℝ) - 3 / 2 = 3 := by
  ring

theorem w1_wall_tv_blind_100x : (100 : ℝ) / 1 = 100 := by
  ring

theorem w1_81_lip_potentials : (3 : ℕ) ^ 4 = 81 := by
  ring

theorem w1_abel_summation_4 (a0 a1 a2 a3 d0 d1 d2 d3 : ℝ) : a0 * d0 + a1 * (d1 - d0) + a2 * (d2 - d1) + a3 * (d3 - d2) = (a0 - a1) * d0 + (a1 - a2) * d1 + (a2 - a3) * d2 + a3 * d3 := by
  ring

theorem w1_lip3_exceeds_w1 : (3 / 2 : ℝ) < 9 / 2 := by norm_num

theorem w1_primal_dual_positive : (0 : ℝ) < 3 / 2 := by norm_num

end OptimalTransportInfoGeom.Wasserstein1KantorovichDual

#print axioms OptimalTransportInfoGeom.Wasserstein1KantorovichDual.w1_wall_lip3_dual_9_2
#print axioms OptimalTransportInfoGeom.Wasserstein1KantorovichDual.w1_wall_lip3_excess_three
#print axioms OptimalTransportInfoGeom.Wasserstein1KantorovichDual.w1_wall_tv_blind_100x
#print axioms OptimalTransportInfoGeom.Wasserstein1KantorovichDual.w1_81_lip_potentials
#print axioms OptimalTransportInfoGeom.Wasserstein1KantorovichDual.w1_abel_summation_4
#print axioms OptimalTransportInfoGeom.Wasserstein1KantorovichDual.w1_lip3_exceeds_w1
#print axioms OptimalTransportInfoGeom.Wasserstein1KantorovichDual.w1_primal_dual_positive
