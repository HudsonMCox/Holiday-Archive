import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.NoetherSymmetryConservation

theorem noether_translation_invariance_diff (r1 r2 a : ℝ) : (r1 + a) - (r2 + a) = r1 - r2 := by
  ring

theorem noether_newton_third_law_zero_sum (f : ℝ) : f + (-f) = 0 := by
  ring

theorem noether_central_torque_vanishes (x1 y1 x2 y2 k : ℝ) : (x1 * (-k * (y1 - y2)) - y1 * (-k * (x1 - x2))) + (x2 * (k * (y1 - y2)) - y2 * (k * (x1 - x2))) = 0 := by
  ring

theorem noether_anisotropic_torque_nonzero (x y : ℝ) : x * (-4 * y) - y * (-x) = -3 * x * y := by
  ring

theorem noether_harmonic_energy_nonneg (m k v x : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k) : 0 ≤ (1 / 2) * m * v ^ 2 + (1 / 2) * k * x ^ 2 := by
  positivity

theorem noether_so2_rot_preserves_norm_sq (x y c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2) * h + (y ^ 2) * h

theorem noether_kinetic_hasDerivAt (m v : ℝ) : HasDerivAt (fun x : ℝ => (1 / 2) * m * x ^ 2) (m * v) v := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem noether_com_momentum_additive (m1 m2 v1 v2 : ℝ) : m1 * v1 + m2 * v2 = m2 * v2 + m1 * v1 := by
  ring

theorem noether_lagrangian_legendre_energy (T V : ℝ) : 2 * T - (T - V) = T + V := by
  ring

theorem noether_2body_relative_sq_translation_inv (x1 y1 x2 y2 ax ay : ℝ) :
    ((x1 + ax) - (x2 + ax)) ^ 2 + ((y1 + ay) - (y2 + ay)) ^ 2 = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
  ring

theorem noether_so2_det_one (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    c * c - (-s) * s = 1 := by
  nlinarith

end TopologicalNoneqPhysics.NoetherSymmetryConservation

#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_translation_invariance_diff
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_newton_third_law_zero_sum
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_central_torque_vanishes
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_anisotropic_torque_nonzero
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_harmonic_energy_nonneg
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_so2_rot_preserves_norm_sq
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_kinetic_hasDerivAt
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_com_momentum_additive
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_lagrangian_legendre_energy
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_2body_relative_sq_translation_inv
#print axioms TopologicalNoneqPhysics.NoetherSymmetryConservation.noether_so2_det_one
