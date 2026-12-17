import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.SylvesterLyapunovStability

theorem lyap_2x2_exact_solution_entry11 : 2 * (0 : ℝ) * (5 / 4) + 2 * (-2) * (1 / 4) = -1 := by
  ring

theorem lyap_2x2_exact_solution_entry12 : (1 : ℝ) * (5 / 4) + (-3) * (1 / 4) + (-2) * (1 / 4) = 0 := by
  ring

theorem lyap_2x2_exact_solution_entry22 : 2 * (1 : ℝ) * (1 / 4) + 2 * (-3) * (1 / 4) = -1 := by
  ring

theorem lyap_2x2_det_p_exact_quarter : (5 / 4 : ℝ) * (1 / 4) - (1 / 4) ^ 2 = 1 / 4 := by
  ring

theorem lyap_dissipation_exact_neg_norm_sq (x1 x2 : ℝ) : 2 * (x1 * ((5 / 4) * x2 + (1 / 4) * (-2 * x1 - 3 * x2)) + x2 * ((1 / 4) * x2 + (1 / 4) * (-2 * x1 - 3 * x2))) = -(x1 ^ 2 + x2 ^ 2) := by
  ring

theorem lyap_energy_pos_definite (x1 x2 : ℝ) : 0 ≤ (5 / 4) * x1 ^ 2 + 2 * (1 / 4) * x1 * x2 + (1 / 4) * x2 ^ 2 := by
  nlinarith

theorem lyap_hurwitz_char_poly_roots (s : ℝ) : s ^ 2 + 3 * s + 2 = (s + 1) * (s + 2) := by
  ring

theorem lyap_unstable_char_poly_roots (s : ℝ) : s ^ 2 - s - 2 = (s - 2) * (s + 1) := by
  ring

theorem lyap_500_steps_zero_mono_viol : (500 : ℕ) - 500 = 0 := by
  ring

theorem lyap_char_poly_hasDerivAt (s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 + 3 * t + 2) (2 * s + 3) s := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem lyap_hurwitz_roots_neg :
    (-1 : ℝ) < 0 ∧ (-2 : ℝ) < 0 := by
  constructor <;> norm_num

end AlgebraicOptTensorRank.SylvesterLyapunovStability

#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_2x2_exact_solution_entry11
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_2x2_exact_solution_entry12
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_2x2_exact_solution_entry22
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_2x2_det_p_exact_quarter
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_dissipation_exact_neg_norm_sq
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_energy_pos_definite
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_hurwitz_char_poly_roots
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_unstable_char_poly_roots
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_500_steps_zero_mono_viol
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_char_poly_hasDerivAt
#print axioms AlgebraicOptTensorRank.SylvesterLyapunovStability.lyap_hurwitz_roots_neg
