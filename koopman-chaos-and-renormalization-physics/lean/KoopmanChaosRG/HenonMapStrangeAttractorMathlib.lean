import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.HenonMapStrangeAttractor

theorem hn_det_jacobian_neg_b (a b x : ℝ) : (-2 * a * x) * 0 - 1 * b = -b := by
  ring

theorem hn_exact_inverse_x (b x : ℝ) (hb : b ≠ 0) : (b * x) / b = x := by
  aesop

theorem hn_exact_inverse_y (a x y : ℝ) : (1 - a * x ^ 2 + y) - 1 + a * x ^ 2 = y := by
  ring

theorem hn_quad_hasDerivAt (a x : ℝ) : HasDerivAt (fun t : ℝ => 1 - a * t ^ 2) (-2 * a * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem hn_wall_conservative_b1 : |(1 : ℝ)| = 1 := by norm_num

end KoopmanChaosRG.HenonMapStrangeAttractor

#print axioms KoopmanChaosRG.HenonMapStrangeAttractor.hn_det_jacobian_neg_b
#print axioms KoopmanChaosRG.HenonMapStrangeAttractor.hn_exact_inverse_x
#print axioms KoopmanChaosRG.HenonMapStrangeAttractor.hn_exact_inverse_y
#print axioms KoopmanChaosRG.HenonMapStrangeAttractor.hn_quad_hasDerivAt
#print axioms KoopmanChaosRG.HenonMapStrangeAttractor.hn_wall_conservative_b1
