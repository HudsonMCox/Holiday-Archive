import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.KamTwistIrrationalTori

theorem kam_standard_map_det_one (c : ℝ) : 1 * (1 + c) - c * 1 = 1 := by
  ring

theorem kam_golden_omega_poly (w s : ℝ) (hs : s ^ 2 = 5) (hw : w = (s - 1) / 2) : w ^ 2 + w - 1 = 0 := by
  ring_nf at *
  nlinarith

theorem kam_diophantine_c_sq_fifth (c : ℝ) (hc : c ^ 2 = 1 / 5) : 5 * c ^ 2 = 1 := by
  aesop

theorem kam_diffusion_coeff_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) k k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kam_k3_quasilinear_diff_45 : (1 / 2 : ℝ) * 3 ^ 2 = 9 / 2 := by
  ring

end KoopmanChaosRG.KamTwistIrrationalTori

#print axioms KoopmanChaosRG.KamTwistIrrationalTori.kam_standard_map_det_one
#print axioms KoopmanChaosRG.KamTwistIrrationalTori.kam_golden_omega_poly
#print axioms KoopmanChaosRG.KamTwistIrrationalTori.kam_diophantine_c_sq_fifth
#print axioms KoopmanChaosRG.KamTwistIrrationalTori.kam_diffusion_coeff_hasDerivAt
#print axioms KoopmanChaosRG.KamTwistIrrationalTori.kam_k3_quasilinear_diff_45
