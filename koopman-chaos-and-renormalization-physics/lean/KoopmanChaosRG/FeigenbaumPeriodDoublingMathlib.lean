import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.FeigenbaumPeriodDoubling

theorem feig_rs2_exact_poly (r s : ℝ) (hs : s ^ 2 = 5) (hr : r = 1 + s) : r ^ 2 - 2 * r - 4 = 0 := by
  linear_combination hs + -hr + (r) * hr + (s) * hr

theorem feig_r2_exact_poly (r s : ℝ) (hs : s ^ 2 = 6) (hr : r = 1 + s) : r ^ 2 - 2 * r - 5 = 0 := by
  linear_combination hs + -hr + (r) * hr + (s) * hr

theorem feig_logistic_crit_half (r : ℝ) : r * (1 - 2 * (1 / 2 : ℝ)) = 0 := by
  ring

theorem feig_logistic_hasDerivAt (r x : ℝ) : HasDerivAt (fun t : ℝ => r * t * (1 - t)) (r * (1 - 2 * x)) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem feig_logistic_complete_sq (x : ℝ) : (1 / 4 : ℝ) - x * (1 - x) = (x - 1 / 2) ^ 2 := by
  ring

theorem feig_wall_tent_mult_sq_exact : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by
  norm_num

end KoopmanChaosRG.FeigenbaumPeriodDoubling

#print axioms KoopmanChaosRG.FeigenbaumPeriodDoubling.feig_rs2_exact_poly
#print axioms KoopmanChaosRG.FeigenbaumPeriodDoubling.feig_r2_exact_poly
#print axioms KoopmanChaosRG.FeigenbaumPeriodDoubling.feig_logistic_crit_half
#print axioms KoopmanChaosRG.FeigenbaumPeriodDoubling.feig_logistic_hasDerivAt
#print axioms KoopmanChaosRG.FeigenbaumPeriodDoubling.feig_logistic_complete_sq
#print axioms KoopmanChaosRG.FeigenbaumPeriodDoubling.feig_wall_tent_mult_sq_exact
