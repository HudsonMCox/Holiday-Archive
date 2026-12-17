import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.VanDerPolRelaxationOscillator

theorem vdp_pump_inner_3_2 : (2 : ℝ) * (1 - (1 / 2 : ℝ) ^ 2) * 1 ^ 2 = 3 / 2 := by
  ring

theorem vdp_diss_outer_neg6 : (2 : ℝ) * (1 - (2 : ℝ) ^ 2) * 1 ^ 2 = -6 := by
  ring

theorem vdp_energy_nonneg (x v : ℝ) : 0 ≤ (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * v ^ 2 := by
  positivity

theorem vdp_pump_sign_inside (x v : ℝ) (hx : x ^ 2 ≤ 1) : 0 ≤ (1 - x ^ 2) * v ^ 2 := by
  positivity

theorem vdp_diss_sign_outside (x v : ℝ) (hx : 1 ≤ x ^ 2) : (1 - x ^ 2) * v ^ 2 ≤ 0 := by
  nlinarith

theorem vdp_cubic_nullcline_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t) (x ^ 2 - 1) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

end KoopmanChaosRG.VanDerPolRelaxationOscillator

#print axioms KoopmanChaosRG.VanDerPolRelaxationOscillator.vdp_pump_inner_3_2
#print axioms KoopmanChaosRG.VanDerPolRelaxationOscillator.vdp_diss_outer_neg6
#print axioms KoopmanChaosRG.VanDerPolRelaxationOscillator.vdp_energy_nonneg
#print axioms KoopmanChaosRG.VanDerPolRelaxationOscillator.vdp_pump_sign_inside
#print axioms KoopmanChaosRG.VanDerPolRelaxationOscillator.vdp_diss_sign_outside
#print axioms KoopmanChaosRG.VanDerPolRelaxationOscillator.vdp_cubic_nullcline_hasDerivAt
