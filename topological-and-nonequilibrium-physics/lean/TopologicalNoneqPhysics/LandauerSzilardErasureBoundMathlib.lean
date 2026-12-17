import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.LandauerSzilardErasureBound

theorem ls_sudden_mean_work_two : (1 / 2 : ℝ) * 0 + (1 / 2) * 4 = 2 := by
  ring

theorem ls_gibbs_p1_quarter : (1 : ℝ) / (1 + 3) = 1 / 4 := by
  ring

theorem ls_bias_prob_sum_one : (1 / 4 : ℝ) + 3 / 4 = 1 := by
  ring

end TopologicalNoneqPhysics.LandauerSzilardErasureBound

#print axioms TopologicalNoneqPhysics.LandauerSzilardErasureBound.ls_sudden_mean_work_two
#print axioms TopologicalNoneqPhysics.LandauerSzilardErasureBound.ls_gibbs_p1_quarter
#print axioms TopologicalNoneqPhysics.LandauerSzilardErasureBound.ls_bias_prob_sum_one
