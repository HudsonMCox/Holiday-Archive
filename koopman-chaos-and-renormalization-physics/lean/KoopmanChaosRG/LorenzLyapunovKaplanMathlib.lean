import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.LorenzLyapunovKaplan

theorem lorenz_liouville_divergence_exact : -((10 : ℝ) + 1 + 8 / 3) = -41 / 3 := by
  ring

theorem lorenz_divergence_strictly_neg (sigma beta : ℝ) (hs : 0 < sigma) (hb : 0 < beta) : -(sigma + 1 + beta) < 0 := by
  grind

theorem lorenz_hopf_threshold_exact : (10 : ℝ) * (10 + 8 / 3 + 3) / (10 - 8 / 3 - 1) = 470 / 19 := by
  ring

theorem lorenz_rho28_supercritical : (470 : ℝ) / 19 < 28 := by
  grind

theorem lorenz_rho15_subcritical : (15 : ℝ) < 470 / 19 := by
  grind

theorem lorenz_origin_fixed_point (sigma beta : ℝ) : sigma * (0 - 0) = 0 ∧ 0 * 0 - beta * 0 = 0 := by
  aesop

theorem lorenz_sym_butterfly_involution (x y : ℝ) : (-x) * (-y) = x * y := by
  ring

theorem lorenz_trapping_lyapunov_nonneg (x y z rho sigma : ℝ) : 0 ≤ x ^ 2 + y ^ 2 + (z - rho - sigma) ^ 2 := by
  nlinarith [sq_nonneg (x), sq_nonneg (y), sq_nonneg (z + (-1 : ℝ) * (rho) + (-1 : ℝ) * (sigma))]

theorem lorenz_energy_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem lorenz_div_neg_standard :
    -((10 : ℝ) + 1 + 8 / 3) < 0 := by
  norm_num

theorem kaplan_yorke_monotone_in_l1 (l1a l1b l3 : ℝ) (h3 : l3 < 0) (hab : l1a ≤ l1b) :
    2 + l1a / (-l3) ≤ 2 + l1b / (-l3) := by
  have hpos : 0 < -l3 := by linarith
  have hdiv : l1a / (-l3) ≤ l1b / (-l3) := div_le_div_of_nonneg_right hab (le_of_lt hpos)
  linarith

end KoopmanChaosRG.LorenzLyapunovKaplan

#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_liouville_divergence_exact
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_divergence_strictly_neg
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_hopf_threshold_exact
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_rho28_supercritical
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_rho15_subcritical
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_origin_fixed_point
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_sym_butterfly_involution
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_trapping_lyapunov_nonneg
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_energy_hasDerivAt
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.lorenz_div_neg_standard
#print axioms KoopmanChaosRG.LorenzLyapunovKaplan.kaplan_yorke_monotone_in_l1
