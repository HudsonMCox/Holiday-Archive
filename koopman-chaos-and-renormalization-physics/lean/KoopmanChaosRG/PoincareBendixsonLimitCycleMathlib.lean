import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.PoincareBendixsonLimitCycle

theorem pb_inner_flux_pos_three : (1 : ℝ) * (4 - 1 ^ 2) = 3 := by
  ring

theorem pb_outer_flux_neg_fifteen : (3 : ℝ) * (4 - 3 ^ 2) = -15 := by
  ring

theorem pb_limit_cycle_r_star_zero : (2 : ℝ) * (4 - 2 ^ 2) = 0 := by
  ring

theorem pb_lyap_nonneg (r mu : ℝ) : 0 ≤ (1 / 2 : ℝ) * (r ^ 2 - mu) ^ 2 := by
  positivity

theorem pb_lyap_diss_nonpos (r mu : ℝ) : -2 * r ^ 2 * (r ^ 2 - mu) ^ 2 ≤ 0 := by
  nlinarith

theorem pb_radial_ode_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => 4 * x - x ^ 3) (4 - 3 * r ^ 2) r := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem pb_annulus_width_two : (3 : ℝ) - 1 = 2 := by norm_num

theorem pb_lyap_init_inner_9_2 : (1 / 2 : ℝ) * (1 ^ 2 - 4) ^ 2 = 9 / 2 := by norm_num

theorem pb_lyap_init_outer_25_2 : (1 / 2 : ℝ) * (3 ^ 2 - 4) ^ 2 = 25 / 2 := by norm_num

end KoopmanChaosRG.PoincareBendixsonLimitCycle

#print axioms KoopmanChaosRG.PoincareBendixsonLimitCycle.pb_inner_flux_pos_three
#print axioms KoopmanChaosRG.PoincareBendixsonLimitCycle.pb_outer_flux_neg_fifteen
#print axioms KoopmanChaosRG.PoincareBendixsonLimitCycle.pb_limit_cycle_r_star_zero
#print axioms KoopmanChaosRG.PoincareBendixsonLimitCycle.pb_lyap_nonneg
#print axioms KoopmanChaosRG.PoincareBendixsonLimitCycle.pb_lyap_diss_nonpos
#print axioms KoopmanChaosRG.PoincareBendixsonLimitCycle.pb_radial_ode_hasDerivAt
#print axioms KoopmanChaosRG.PoincareBendixsonLimitCycle.pb_annulus_width_two
#print axioms KoopmanChaosRG.PoincareBendixsonLimitCycle.pb_lyap_init_inner_9_2
#print axioms KoopmanChaosRG.PoincareBendixsonLimitCycle.pb_lyap_init_outer_25_2
