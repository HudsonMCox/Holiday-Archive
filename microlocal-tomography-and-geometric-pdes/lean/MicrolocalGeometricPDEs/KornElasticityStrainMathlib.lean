import Mathlib.Tactic

/-!
# Korn's First Inequality in Linear Elasticity and Rigid-Rotation Boundary (Mathlib4)

Formal verification of the exact pointwise 2D Korn-strain identity
`2 ||eps(A)||_F^2 - ||A||_F^2 = (tr A)^2 - 2 det(A)`, Pythagorean decomposition
of any matrix into symmetric strain and skew-symmetric spin tensors, and the
rigid infinitesimal rotation counterexample `A = [[0, -1], [1, 0]]` with
`eps(A) = 0` yet `||A||_F^2 = 2`.
-/

namespace MicrolocalGeometricPDEs.KornElasticityStrain

theorem ke_pointwise_korn_identity (a b c d : ℝ) :
    2 * (a ^ 2 + 2 * ((b + c) / 2) ^ 2 + d ^ 2) - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
      (a + d) ^ 2 - 2 * (a * d - b * c) := by ring

theorem ke_sym_skew_pythagoras (b c : ℝ) :
    ((b + c) / 2) ^ 2 + ((b - c) / 2) ^ 2 = (b ^ 2 + c ^ 2) / 2 := by ring

theorem ke_matrix_sym_skew_split (a b c d : ℝ) :
    (a ^ 2 + 2 * ((b + c) / 2) ^ 2 + d ^ 2) + 2 * ((b - c) / 2) ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by ring

theorem ke_strain_le_grad_pointwise (a b c d : ℝ) :
    a ^ 2 + 2 * ((b + c) / 2) ^ 2 + d ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  nlinarith [sq_nonneg (b - c)]

theorem ke_korn_integrated_bound (grad_sq div_sq eps_sq : ℝ)
    (hid : 2 * eps_sq = grad_sq + div_sq) (hdiv : 0 ≤ div_sq) :
    grad_sq ≤ 2 * eps_sq := by linarith

theorem ke_div_free_sharp (grad_sq eps_sq : ℝ) (hid : 2 * eps_sq = grad_sq + 0) :
    2 * eps_sq = grad_sq := by linarith

theorem ke_rigid_rotation_strain_zero : ((-1 : ℝ) + 1) / 2 = 0 := by norm_num

theorem ke_rigid_rotation_grad_sq :
    (0 : ℝ) ^ 2 + (-1) ^ 2 + 1 ^ 2 + 0 ^ 2 = 2 := by norm_num

theorem ke_rigid_rotation_skew_det : (0 : ℝ) * 0 - (-1) * 1 = 1 := by norm_num

theorem ke_strain_nonneg (a b c d : ℝ) :
    0 ≤ a ^ 2 + 2 * ((b + c) / 2) ^ 2 + d ^ 2 := by positivity
end MicrolocalGeometricPDEs.KornElasticityStrain

#print axioms MicrolocalGeometricPDEs.KornElasticityStrain.ke_pointwise_korn_identity
#print axioms MicrolocalGeometricPDEs.KornElasticityStrain.ke_matrix_sym_skew_split
#print axioms MicrolocalGeometricPDEs.KornElasticityStrain.ke_korn_integrated_bound
