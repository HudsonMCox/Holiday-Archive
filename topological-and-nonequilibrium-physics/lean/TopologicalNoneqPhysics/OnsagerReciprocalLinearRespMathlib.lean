import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.OnsagerReciprocalLinearResp

theorem onsager_sym_det_eleven : (5 : ℝ) * 3 - 2 * 2 = 11 := by
  ring

theorem onsager_entropy_prod_nonneg (x y : ℝ) : 0 ≤ 5 * x ^ 2 + 4 * x * y + 3 * y ^ 2 := by
  nlinarith [sq_nonneg (x + ((2 : ℝ) / 5) * (y)), sq_nonneg (y)]

theorem onsager_kelvin_thomson_exact (T L11 L12 : ℝ) (hT : T ≠ 0) (hL : L11 ≠ 0) : L12 / L11 = T * (L12 / (T * L11)) := by
  grind

theorem onsager_wall_hall_zero_diss (b x y : ℝ) : b * x * y + (-b) * y * x = 0 := by
  ring

theorem onsager_wall_hall_asym_eight : (4 : ℝ) - (-4) = 8 := by
  ring

theorem onsager_entropy_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 5 * t ^ 2) (10 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem onsager_trace_eight : (5 : ℝ) + 3 = 8 := by
  ring

theorem onsager_entropy_complete_sq (x y : ℝ) :
    5 * (5 * x ^ 2 + 4 * x * y + 3 * y ^ 2) = (5 * x + 2 * y) ^ 2 + 11 * y ^ 2 := by
  ring

theorem onsager_min_eig_charpoly (e s : ℝ) (hs : s ^ 2 = 5) (he : e = 4 - s) :
    e ^ 2 - 8 * e + 11 = 0 := by
  subst he
  nlinarith [hs]

theorem onsager_bad_det_neg : (5 : ℝ) * 3 - 4 * 4 < 0 := by
  norm_num

theorem onsager_hall_skew_sum_zero (b : ℝ) : b + (-b) = 0 := by
  ring

end TopologicalNoneqPhysics.OnsagerReciprocalLinearResp

#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_sym_det_eleven
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_entropy_prod_nonneg
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_kelvin_thomson_exact
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_wall_hall_zero_diss
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_wall_hall_asym_eight
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_entropy_hasDerivAt
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_trace_eight
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_entropy_complete_sq
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_min_eig_charpoly
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_bad_det_neg
#print axioms TopologicalNoneqPhysics.OnsagerReciprocalLinearResp.onsager_hall_skew_sum_zero
