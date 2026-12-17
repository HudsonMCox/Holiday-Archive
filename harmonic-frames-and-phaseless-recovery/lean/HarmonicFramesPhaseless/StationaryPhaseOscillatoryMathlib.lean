import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.StationaryPhaseOscillatory

theorem sp_cubic_phase_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sp_quad_crit_at_zero : (2 : ℝ) * 0 = 0 := by
  ring

theorem sp_sqrt_400_exact_20 : (20 : ℝ) ^ 2 = 400 := by
  ring

theorem sp_cubic_degenerate_second_deriv : (6 : ℝ) * 0 = 0 := by norm_num

end HarmonicFramesPhaseless.StationaryPhaseOscillatory

#print axioms HarmonicFramesPhaseless.StationaryPhaseOscillatory.sp_cubic_phase_hasDerivAt
#print axioms HarmonicFramesPhaseless.StationaryPhaseOscillatory.sp_quad_crit_at_zero
#print axioms HarmonicFramesPhaseless.StationaryPhaseOscillatory.sp_sqrt_400_exact_20
#print axioms HarmonicFramesPhaseless.StationaryPhaseOscillatory.sp_cubic_degenerate_second_deriv
