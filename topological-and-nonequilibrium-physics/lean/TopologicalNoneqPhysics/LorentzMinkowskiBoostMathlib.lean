import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.LorentzMinkowskiBoost

theorem lorentz_interval_algebraic_invariance (g v t x : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) : (g * (t - v * x)) ^ 2 - (g * (x - v * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2) * hg + -(x ^ 2) * hg

theorem lorentz_pythagorean_dispersion_06 : (5 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2 = 1 := by
  ring

theorem lorentz_null_cone_preserved (g v t : ℝ) : (g * (t - v * t)) ^ 2 - (g * (t - v * t)) ^ 2 = 0 := by
  ring

theorem lorentz_gamma_sq_denom_hasDerivAt (v : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * v) v := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem lorentz_composition_comm (u v : ℝ) :
    (u + v) / (1 + u * v) = (v + u) / (1 + v * u) := by
  ring

theorem lorentz_minkowski_diag_det (g v : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    g * g - (-g * v) * (-g * v) = 1 := by
  linarith

end TopologicalNoneqPhysics.LorentzMinkowskiBoost

#print axioms TopologicalNoneqPhysics.LorentzMinkowskiBoost.lorentz_interval_algebraic_invariance
#print axioms TopologicalNoneqPhysics.LorentzMinkowskiBoost.lorentz_pythagorean_dispersion_06
#print axioms TopologicalNoneqPhysics.LorentzMinkowskiBoost.lorentz_null_cone_preserved
#print axioms TopologicalNoneqPhysics.LorentzMinkowskiBoost.lorentz_gamma_sq_denom_hasDerivAt
#print axioms TopologicalNoneqPhysics.LorentzMinkowskiBoost.lorentz_composition_comm
#print axioms TopologicalNoneqPhysics.LorentzMinkowskiBoost.lorentz_minkowski_diag_det
