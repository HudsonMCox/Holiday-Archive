import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.FermiDiracSommerfeldGas

theorem fd_particle_hole_alg (u : ℝ) (hu : 0 < u) : 1 / (u + 1) + 1 / (1 / u + 1) = 1 := by
  field_simp; ring

theorem fd_t0_ground_energy_50 : (1 / 2 : ℝ) * 10 ^ 2 = 50 := by
  ring

theorem fd_sommerfeld_hasDerivAt (e0 c t : ℝ) : HasDerivAt (fun x : ℝ => e0 + c * x ^ 2) (2 * c * t) t := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

end TopologicalNoneqPhysics.FermiDiracSommerfeldGas

#print axioms TopologicalNoneqPhysics.FermiDiracSommerfeldGas.fd_particle_hole_alg
#print axioms TopologicalNoneqPhysics.FermiDiracSommerfeldGas.fd_t0_ground_energy_50
#print axioms TopologicalNoneqPhysics.FermiDiracSommerfeldGas.fd_sommerfeld_hasDerivAt
