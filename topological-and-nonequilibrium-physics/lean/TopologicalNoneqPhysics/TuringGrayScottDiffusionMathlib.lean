import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.TuringGrayScottDiffusion

theorem turing_det_qstar_exact_neg_409_120 : 30 * (23 / 60 : ℝ) ^ 2 - 23 * (23 / 60) + 1 = -409 / 120 := by
  ring

theorem turing_det_qstar_strictly_neg : (-409 / 120 : ℝ) < 0 := by
  nlinarith

theorem turing_equal_diff_det_always_pos (q : ℝ) (hq : 0 ≤ q) : 0 < q ^ 2 + 0.2 * q + 1 := by
  nlinarith

theorem turing_equal_diff_trace_always_neg (q : ℝ) (hq : 0 ≤ q) : -0.2 - 2 * q < 0 := by
  nlinarith

theorem turing_dispersion_poly_hasDerivAt (q : ℝ) : HasDerivAt (fun t : ℝ => 30 * t ^ 2 - 23 * t + 1) (60 * q - 23) q := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem turing_qstar_zero_deriv : (60 : ℝ) * (23 / 60) - 23 = 0 := by
  ring

theorem turing_qstar_pos :
    (0 : ℝ) < 23 / 60 := by
  norm_num

end TopologicalNoneqPhysics.TuringGrayScottDiffusion

#print axioms TopologicalNoneqPhysics.TuringGrayScottDiffusion.turing_det_qstar_exact_neg_409_120
#print axioms TopologicalNoneqPhysics.TuringGrayScottDiffusion.turing_det_qstar_strictly_neg
#print axioms TopologicalNoneqPhysics.TuringGrayScottDiffusion.turing_equal_diff_det_always_pos
#print axioms TopologicalNoneqPhysics.TuringGrayScottDiffusion.turing_equal_diff_trace_always_neg
#print axioms TopologicalNoneqPhysics.TuringGrayScottDiffusion.turing_dispersion_poly_hasDerivAt
#print axioms TopologicalNoneqPhysics.TuringGrayScottDiffusion.turing_qstar_zero_deriv
#print axioms TopologicalNoneqPhysics.TuringGrayScottDiffusion.turing_qstar_pos
