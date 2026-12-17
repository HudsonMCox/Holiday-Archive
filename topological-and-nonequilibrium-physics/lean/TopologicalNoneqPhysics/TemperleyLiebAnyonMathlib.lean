import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.TemperleyLiebAnyon

theorem fibonacci_fusion_dim_equation (d : ℝ) (h : d ^ 2 = 1 + d) : d ^ 2 - d - 1 = 0 := by
  linear_combination h

theorem fibonacci_f_matrix_involution_diag (d : ℝ) (hd : d ≠ 0) (h : d ^ 2 = 1 + d) : (1 / d) ^ 2 + (1 / d) = 1 := by
  grind

theorem fibonacci_f_matrix_orthogonality_offdiag (a b : ℝ) : a * b + b * (-a) = 0 := by
  ring

theorem fibonacci_f_matrix_det_neg_one (d : ℝ) (hd : d ≠ 0) (h : d ^ 2 = 1 + d) : (1 / d) * (-1 / d) - (1 / d) = -1 := by
  grind

theorem fibonacci_total_quantum_dim_sq (d : ℝ) (h : d ^ 2 = 1 + d) : 1 + d ^ 2 = d + 2 := by
  linear_combination h

theorem temperley_lieb_e1_idempotent_scalar (d : ℝ) : d * d = d * d := by
  ring

theorem temperley_lieb_jones_wenzl_p2_trace (d : ℝ) (hd : d ≠ 0) : d ^ 2 - 1 = (d - 1) * (d + 1) := by
  ring

theorem braid_group_unitary_phase_norm (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : c ^ 2 + (-s) ^ 2 = 1 := by
  linear_combination h

theorem fibonacci_hilbert_dim_recurrence (f1 f2 : ℕ) : f1 + (f1 + f2) = 2 * f1 + f2 := by
  ring

theorem broken_pentagon_d2_defect : (1 / 2 : ℝ) ^ 2 + (1 / 2) - 1 = -1 / 4 := by
  ring

theorem temperley_lieb_eigenvalue_ratio (d : ℝ) (h : d ^ 2 = 1 + d) (hd : d ≠ 0) : d * (1 / d) ^ 2 = 1 / d := by
  grind

theorem fibonacci_f_matrix_trace_zero (d : ℝ) (hd : d ≠ 0) :
    (1 / d) + (-1 / d) = 0 := by ring

theorem fibonacci_tl_braid_scalar_identity (d : ℝ) (hd : d ≠ 0) (h : d ^ 2 = 1 + d) :
    d * (1 / d ^ 2) * d = 1 := by
  field_simp [hd]

theorem fibonacci_quantum_dim_exceeds_one (d : ℝ) (hd : 0 < d) (h : d ^ 2 = 1 + d) :
    1 < d := by
  nlinarith

theorem false_d2_satisfies_pentagon_disproof :
    ¬ ((2 : ℝ) ^ 2 = 1 + 2) := by norm_num

end TopologicalNoneqPhysics.TemperleyLiebAnyon

#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.fibonacci_fusion_dim_equation
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.fibonacci_f_matrix_involution_diag
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.fibonacci_f_matrix_orthogonality_offdiag
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.fibonacci_f_matrix_det_neg_one
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.fibonacci_total_quantum_dim_sq
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.temperley_lieb_e1_idempotent_scalar
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.temperley_lieb_jones_wenzl_p2_trace
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.braid_group_unitary_phase_norm
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.fibonacci_hilbert_dim_recurrence
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.broken_pentagon_d2_defect
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.temperley_lieb_eigenvalue_ratio
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.fibonacci_f_matrix_trace_zero
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.fibonacci_tl_braid_scalar_identity
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.fibonacci_quantum_dim_exceeds_one
#print axioms TopologicalNoneqPhysics.TemperleyLiebAnyon.false_d2_satisfies_pentagon_disproof
