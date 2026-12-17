import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.HamiltonJacobiSymplectic

theorem symp_verlet_jacobian_det_exact_one (dt fp1 fp2 : ℝ) : (1 + (1 / 2) * dt ^ 2 * fp1) * (1 + (1 / 2) * dt ^ 2 * fp2) - dt * ((1 / 2) * dt * fp1 + (1 / 2) * dt * fp2 * (1 + (1 / 2) * dt ^ 2 * fp1)) = 1 := by
  ring

theorem symp_euler_jacobian_det_gt_one (dt q : ℝ) (hdt : dt ≠ 0) : 1 < 1 + dt ^ 2 * (1 + 3 * q ^ 2) := by
  norm_num at *
  positivity

theorem symp_duffing_energy_nonneg (q p : ℝ) : 0 ≤ p ^ 2 / 2 + q ^ 2 / 2 + q ^ 4 / 4 := by
  positivity

theorem symp_duffing_potential_hasDerivAt (q : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2 + x ^ 4 / 4) (q + q ^ 3) q := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem symp_duffing_quartic_nonneg (q : ℝ) :
    0 ≤ q ^ 4 / 4 := by
  positivity

theorem symp_verlet_shear_det_one (a : ℝ) :
    1 * 1 - a * 0 = 1 := by
  ring

theorem symp_euler_det_strictly_expanding (h : ℝ) (hh : h ≠ 0) :
    1 < 1 + h ^ 2 := by
  have hp : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  linarith

end TopologicalNoneqPhysics.HamiltonJacobiSymplectic

#print axioms TopologicalNoneqPhysics.HamiltonJacobiSymplectic.symp_verlet_jacobian_det_exact_one
#print axioms TopologicalNoneqPhysics.HamiltonJacobiSymplectic.symp_euler_jacobian_det_gt_one
#print axioms TopologicalNoneqPhysics.HamiltonJacobiSymplectic.symp_duffing_energy_nonneg
#print axioms TopologicalNoneqPhysics.HamiltonJacobiSymplectic.symp_duffing_potential_hasDerivAt
#print axioms TopologicalNoneqPhysics.HamiltonJacobiSymplectic.symp_duffing_quartic_nonneg
#print axioms TopologicalNoneqPhysics.HamiltonJacobiSymplectic.symp_verlet_shear_det_one
#print axioms TopologicalNoneqPhysics.HamiltonJacobiSymplectic.symp_euler_det_strictly_expanding
