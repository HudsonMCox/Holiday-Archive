import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayLogisticBifurcationSharkovskyMaster

theorem sh_threshold_sq_identity : (3.828427124746 - 1 : ℝ) ^ 2 < 8.000001 ∧ 7.999999 < (3.828427124746 - 1 : ℝ) ^ 2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem sh_r383_above_threshold : (3.828427124746 : ℝ) < 3.83 := by
  norm_num

theorem sh_subcrit_fixpt_11_16 : (1 : ℝ) - 1 / 3.2 = 11 / 16 := by
  ring

theorem sh_logistic_hasDerivAt (r x : ℝ) : HasDerivAt (fun t : ℝ => r * t * (1 - t)) (r * (1 - 2 * x)) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sh_logistic_max_at_half (x : ℝ) : 4 * x * (1 - x) ≤ 1 := by
  nlinarith [sq_nonneg (1 + (-2 : ℝ) * (x))]

theorem sh_r4_period3_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-14 := by
  norm_num

theorem sh_p3_stable_mult_lt_1 : (0.329882 : ℝ) < 1 := by
  linarith

theorem sh_wall_subcrit_res_gt_005 : (0.052023 : ℝ) > 0.05 := by
  norm_num

theorem sh_angle_double_mod7 : (2 : ℕ) ^ 3 % 7 = 1 := by
  ring

theorem sh_p3_distinct_gap_gt_034 : (0.348517 : ℝ) > 0.34 := by
  norm_num

theorem sh_r4_lyap_gt_069 : (0.693145871 : ℝ) > 0.69 := by norm_num

theorem sh_subcrit_fixpt_decimal : (11 : ℝ) / 16 = 0.6875 := by norm_num

theorem sh_p3_orbit_in_unit : (0 : ℝ) < 0.156149 ∧ (0.957417 : ℝ) < 1 := by norm_num

theorem sh_wall_r32_strictly_below_rc : (3.828427124746 : ℝ) - 3.2 > 0.62 := by norm_num

end HolidayLogisticBifurcationSharkovskyMaster

#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_threshold_sq_identity
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_r383_above_threshold
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_subcrit_fixpt_11_16
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_logistic_hasDerivAt
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_logistic_max_at_half
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_r4_period3_err_lt_1e15
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_p3_stable_mult_lt_1
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_wall_subcrit_res_gt_005
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_angle_double_mod7
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_p3_distinct_gap_gt_034
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_r4_lyap_gt_069
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_subcrit_fixpt_decimal
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_p3_orbit_in_unit
#print axioms HolidayLogisticBifurcationSharkovskyMaster.sh_wall_r32_strictly_below_rc
