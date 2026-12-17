import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.LogisticBifurcationSharkovsky

theorem sh_logistic_hasDerivAt (r x : ℝ) : HasDerivAt (fun t : ℝ => r * t * (1 - t)) (r * (1 - 2 * x)) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sh_logistic_max_at_half (x : ℝ) : 4 * x * (1 - x) ≤ 1 := by
  nlinarith [sq_nonneg (1 + (-2 : ℝ) * (x))]

theorem sh_angle_double_mod7 : (2 : ℕ) ^ 3 % 7 = 1 := by
  ring

end KoopmanChaosRG.LogisticBifurcationSharkovsky

#print axioms KoopmanChaosRG.LogisticBifurcationSharkovsky.sh_logistic_hasDerivAt
#print axioms KoopmanChaosRG.LogisticBifurcationSharkovsky.sh_logistic_max_at_half
#print axioms KoopmanChaosRG.LogisticBifurcationSharkovsky.sh_angle_double_mod7
