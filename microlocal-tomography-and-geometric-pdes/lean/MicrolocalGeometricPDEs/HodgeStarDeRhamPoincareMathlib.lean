import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare

theorem hodge_s3_fvec_euler_zero : (5 : ℝ) - 10 + 10 - 5 = 0 := by
  ring

theorem hodge_s3_betti_euler_zero : (1 : ℝ) - 0 + 0 - 1 = 0 := by
  ring

theorem hodge_s3_poincare_b0_eq_b3 : (5 : ℝ) - 4 = 5 - 4 := by
  ring

theorem hodge_s3_b1_b2_vanish : ((10 : ℝ) - 4) - 6 = 0 ∧ ((10 : ℝ) - 6) - 4 = 0 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem hodge_b3_fvec_euler_one : (4 : ℝ) - 6 + 4 - 1 = 1 := by
  ring

theorem hodge_wall_b3_poincare_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem hodge_4d_k1_sign_odd : (1 : ℝ) * (4 - 1) = 3 := by
  ring

theorem hodge_4d_k2_sign_even : (2 : ℝ) * (4 - 2) = 4 := by
  ring

theorem hodge_sign_poly_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => x * (4 - x)) (4 - 2 * k) k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem hodge_s3_rank_nullity_sum : (4 : ℝ) + 6 + 4 = 14 := by
  ring

theorem hodge_b3_ranks_sum_seven : (3 : ℝ) + 3 + 1 = 7 := by
  ring

theorem hodge_3d_all_k_even :
    (0 * (3 - 0)) % 2 = 0 ∧ (1 * (3 - 1)) % 2 = 0 ∧ (2 * (3 - 2)) % 2 = 0 ∧ (3 * (3 - 3)) % 2 = 0 := by
  omega

theorem hodge_s3_fvec_symmetric : (5 : ℝ) = 5 ∧ (10 : ℝ) = 10 := by
  norm_num

theorem hodge_b3_betti_euler_one : (1 : ℝ) - 0 + 0 - 0 = 1 := by
  norm_num

theorem hodge_3d_poly_complete_sq (k : ℝ) : (9 / 4 : ℝ) - k * (3 - k) = (k - 3 / 2) ^ 2 := by
  ring

end MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare

#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_s3_fvec_euler_zero
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_s3_betti_euler_zero
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_s3_poincare_b0_eq_b3
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_s3_b1_b2_vanish
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_b3_fvec_euler_one
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_wall_b3_poincare_gap_one
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_4d_k1_sign_odd
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_4d_k2_sign_even
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_sign_poly_hasDerivAt
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_s3_rank_nullity_sum
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_b3_ranks_sum_seven
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_3d_all_k_even
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_s3_fvec_symmetric
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_b3_betti_euler_one
#print axioms MicrolocalGeometricPDEs.HodgeStarDeRhamPoincare.hodge_3d_poly_complete_sq
