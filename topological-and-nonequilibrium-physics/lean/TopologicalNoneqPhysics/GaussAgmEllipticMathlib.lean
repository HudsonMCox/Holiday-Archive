import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.GaussAgmElliptic

theorem agm_step_difference_sq_identity (a b : ℝ) : ((a + b) / 2) ^ 2 - a * b = ((a - b) / 2) ^ 2 := by
  ring

theorem agm_am_ge_gm_sq (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem agm_arithmetic_mean_monotone_decr (a b : ℝ) (h : b ≤ a) : (a + b) / 2 ≤ a := by
  nlinarith

theorem agm_arithmetic_mean_ge_b (a b : ℝ) (h : b ≤ a) : b ≤ (a + b) / 2 := by
  nlinarith

theorem agm_quadratic_convergence_gap (a b : ℝ) (h : b ≤ a) : (a + b) / 2 - b = (a - b) / 2 := by
  ring

theorem agm_fixed_point_equal_args (a : ℝ) : (a + a) / 2 = a := by
  ring

theorem elliptic_modulus_complement_sum_one (k kp : ℝ) (h : k ^ 2 + kp ^ 2 = 1) : kp ^ 2 = 1 - k ^ 2 := by
  linear_combination h

theorem agm_scale_homogeneity (c a b : ℝ) : (c * a + c * b) / 2 = c * ((a + b) / 2) := by
  ring

theorem agm_gap_sq_hasDerivAt (b a : ℝ) : HasDerivAt (fun x : ℝ => ((x - b) / 2) ^ 2) ((a - b) / 2) a := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem agm_landen_step_nonneg (a b : ℝ) :
    0 ≤ ((a + b) / 2) ^ 2 - a * b := by
  have h : ((a + b) / 2) ^ 2 - a * b = ((a - b) / 2) ^ 2 := by ring
  rw [h]
  positivity

theorem agm_quadratic_error_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    ((a - b) / 2) ^ 2 ≤ (a - b) ^ 2 / 4 := by
  linarith

theorem elliptic_complement_sq_pos (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    0 < 1 - k ^ 2 := by
  nlinarith

end TopologicalNoneqPhysics.GaussAgmElliptic

#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_step_difference_sq_identity
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_am_ge_gm_sq
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_arithmetic_mean_monotone_decr
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_arithmetic_mean_ge_b
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_quadratic_convergence_gap
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_fixed_point_equal_args
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.elliptic_modulus_complement_sum_one
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_scale_homogeneity
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_gap_sq_hasDerivAt
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_landen_step_nonneg
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.agm_quadratic_error_bound
#print axioms TopologicalNoneqPhysics.GaussAgmElliptic.elliptic_complement_sq_pos
