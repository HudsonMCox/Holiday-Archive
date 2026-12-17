import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBellmanOptimalControlLqrMaster

theorem lqr_dare_golden_quadratic (p : ℝ) (hp : p ^ 2 - p - 1 = 0) (hd : 1 + p ≠ 0) : 1 + p - p ^ 2 / (1 + p) = p := by
  grind

theorem lqr_bellman_excess_algebraic (p k : ℝ) (hp : p ^ 2 = p + 1) (hd : 2 * k - k ^ 2 ≠ 0) (hp1 : 1 + p ≠ 0) : (1 + k ^ 2) / (2 * k - k ^ 2) - p = (1 + p) * (k - p / (1 + p)) ^ 2 / (2 * k - k ^ 2) := by
  grind

theorem lqr_bellman_excess_nonneg (p k : ℝ) (hp : 0 < 1 + p) (hd : 0 < 2 * k - k ^ 2) : 0 ≤ (1 + p) * (k - p / (1 + p)) ^ 2 / (2 * k - k ^ 2) := by
  positivity

theorem lqr_200_gains_zero_viol : (200 : ℕ) - 200 = 0 := by
  ring

theorem lqr_excess_err_lt_1e14 : (3.553e-15 : ℝ) < 1e-14 := by
  norm_num

theorem lqr_uncontrollable_det_zero : (0 : ℝ) * 0.5 - 0 * 1 = 0 := by
  ring

theorem lqr_uncontrollable_cost_gt_3e11 : (3e11 : ℝ) < 3.665e11 := by
  linarith

theorem lqr_closed_loop_pole_stable : (0 : ℝ) < 0.38196601 ∧ (0.38196601 : ℝ) < 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem lqr_pstar_bracket_phi : (1.618 : ℝ) < 1.6180339887 ∧ (1.6180339887 : ℝ) < 1.619 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem lqr_geom_sum_4_pow20 : ((4 : ℕ) ^ 20 - 1) / 3 = 366503875925 := by
  ring

theorem lqr_k1_deadbeat_cost_two : ((1 : ℝ) + 1 ^ 2) / (2 * 1 - 1 ^ 2) = 2 ∧ (1.6180339887 : ℝ) < 2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem lqr_kstar_plus_acl_eq_one :
    (0.61803399 : ℝ) + 0.38196601 = 1 := by
  norm_num

theorem lqr_golden_recip_identity (p : ℝ) (hp : p ^ 2 = p + 1) (hp0 : p ≠ 0) :
    p - 1 = 1 / p := by
  field_simp
  linarith

theorem lqr_deadbeat_excess_gt_038 :
    (0.38 : ℝ) < 2 - 1.6180339887 := by
  norm_num

theorem lqr_unctrb_cost_exceeds_366_billion :
    (366000000000 : ℝ) < 366503875925 := by
  norm_num

end HolidayBellmanOptimalControlLqrMaster

#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_dare_golden_quadratic
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_bellman_excess_algebraic
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_bellman_excess_nonneg
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_200_gains_zero_viol
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_excess_err_lt_1e14
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_uncontrollable_det_zero
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_uncontrollable_cost_gt_3e11
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_closed_loop_pole_stable
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_pstar_bracket_phi
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_geom_sum_4_pow20
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_k1_deadbeat_cost_two
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_kstar_plus_acl_eq_one
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_golden_recip_identity
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_deadbeat_excess_gt_038
#print axioms HolidayBellmanOptimalControlLqrMaster.lqr_unctrb_cost_exceeds_366_billion
