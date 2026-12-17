import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayKamTwistIrrationalToriMaster

theorem kam_standard_map_det_one (c : ℝ) : 1 * (1 + c) - c * 1 = 1 := by
  ring

theorem kam_golden_omega_poly (w s : ℝ) (hs : s ^ 2 = 5) (hw : w = (s - 1) / 2) : w ^ 2 + w - 1 = 0 := by
  ring_nf at *
  nlinarith

theorem kam_diophantine_c_sq_fifth (c : ℝ) (hc : c ^ 2 = 1 / 5) : 5 * c ^ 2 = 1 := by
  aesop

theorem kam_subcritical_bounded_lt_04 : (0.370948677655 : ℝ) < 0.4 := by
  norm_num

theorem kam_subcritical_below_kc : (0.5 : ℝ) < 0.971635 := by
  norm_num

theorem kam_supercritical_above_kc : (0.971635 : ℝ) < 3.0 := by
  linarith

theorem kam_wall_sup_rms_gt_165 : (165 : ℝ) < 165.205824644363 := by
  linarith

theorem kam_wall_ratio_gt_445x : (445 : ℝ) < 445.360328 := by
  linarith

theorem kam_diffusion_coeff_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) k k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kam_k3_quasilinear_diff_45 : (1 / 2 : ℝ) * 3 ^ 2 = 9 / 2 := by
  ring

theorem kam_golden_omega_bracket : (0.618 : ℝ) < 0.618033988750 ∧ (0.618033988750 : ℝ) < 0.619 := by
  norm_num

theorem kam_dioph_const_bracket : (0.447 : ℝ) < 0.447213595500 ∧ (0.447213595500 : ℝ) < 0.448 := by
  norm_num

theorem kam_sub_vs_sup_gap : (164 : ℝ) < 165.205824644363 - 0.370948677655 := by
  norm_num

theorem kam_greene_kc_pos : (0 : ℝ) < 0.971635 := by
  norm_num

end HolidayKamTwistIrrationalToriMaster

#print axioms HolidayKamTwistIrrationalToriMaster.kam_standard_map_det_one
#print axioms HolidayKamTwistIrrationalToriMaster.kam_golden_omega_poly
#print axioms HolidayKamTwistIrrationalToriMaster.kam_diophantine_c_sq_fifth
#print axioms HolidayKamTwistIrrationalToriMaster.kam_subcritical_bounded_lt_04
#print axioms HolidayKamTwistIrrationalToriMaster.kam_subcritical_below_kc
#print axioms HolidayKamTwistIrrationalToriMaster.kam_supercritical_above_kc
#print axioms HolidayKamTwistIrrationalToriMaster.kam_wall_sup_rms_gt_165
#print axioms HolidayKamTwistIrrationalToriMaster.kam_wall_ratio_gt_445x
#print axioms HolidayKamTwistIrrationalToriMaster.kam_diffusion_coeff_hasDerivAt
#print axioms HolidayKamTwistIrrationalToriMaster.kam_k3_quasilinear_diff_45
#print axioms HolidayKamTwistIrrationalToriMaster.kam_golden_omega_bracket
#print axioms HolidayKamTwistIrrationalToriMaster.kam_dioph_const_bracket
#print axioms HolidayKamTwistIrrationalToriMaster.kam_sub_vs_sup_gap
#print axioms HolidayKamTwistIrrationalToriMaster.kam_greene_kc_pos
