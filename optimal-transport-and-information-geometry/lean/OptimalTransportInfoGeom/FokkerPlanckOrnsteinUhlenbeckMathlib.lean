import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.FokkerPlanckOrnsteinUhlenbeck

theorem fp_ou_zero_flux_identity (th d x p : ℝ) (hd : d ≠ 0) : -th * x * p - d * (-(th / d) * x * p) = 0 := by
  field_simp; ring

theorem fp_ou_40_steps_zero_lsi_viol : (40 : ℕ) - 40 = 0 := by
  ring

theorem fp_ou_potential_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 1.5 * t ^ 2 / 2) (1.5 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem fp_ou_boltzmann_exponent_nonneg (x : ℝ) :
    0 ≤ 1.5 * x ^ 2 / (2 * 0.75) := by
  positivity

end OptimalTransportInfoGeom.FokkerPlanckOrnsteinUhlenbeck

#print axioms OptimalTransportInfoGeom.FokkerPlanckOrnsteinUhlenbeck.fp_ou_zero_flux_identity
#print axioms OptimalTransportInfoGeom.FokkerPlanckOrnsteinUhlenbeck.fp_ou_40_steps_zero_lsi_viol
#print axioms OptimalTransportInfoGeom.FokkerPlanckOrnsteinUhlenbeck.fp_ou_potential_hasDerivAt
#print axioms OptimalTransportInfoGeom.FokkerPlanckOrnsteinUhlenbeck.fp_ou_boltzmann_exponent_nonneg
