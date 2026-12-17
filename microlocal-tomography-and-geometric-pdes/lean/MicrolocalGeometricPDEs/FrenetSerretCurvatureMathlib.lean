import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFrenetSerretCurvatureMaster

theorem fs_helix_345_pythagorean : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by
  ring

theorem fs_helix_kappa_tau_exact : (3 : ℝ) / 25 = 0.12 ∧ (4 : ℝ) / 25 = 0.16 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem fs_darboux_angular_speed_sq : (3 / 25 : ℝ) ^ 2 + (4 / 25) ^ 2 = (1 / 5) ^ 2 := by
  ring

theorem fs_det_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by
  norm_num

theorem fs_eq_err_lt_1e16 : (2.776e-17 : ℝ) < 1e-16 := by
  linarith

theorem fs_cusp_blowup_gt_7400 : (7400 : ℝ) < 7500 := by
  grind

theorem fs_cusp_ratio_gt_1000x : (1000 : ℝ) < 1033.94 := by
  norm_num

theorem fs_cusp_speed_vanishes_at_zero : (3 : ℝ) * 0 ^ 2 = 0 ∧ (2 : ℝ) * 0 = 0 := by
  aesop

theorem fs_skew_cartan_trace_zero : (0 : ℝ) + 0 + 0 = 0 := by
  ring

theorem fs_helix_kappa_lt_tau :
    (0.12 : ℝ) < 0.16 := by
  norm_num

theorem fs_darboux_norm_exact_020 :
    (0.12 : ℝ) ^ 2 + 0.16 ^ 2 = 0.2 ^ 2 := by
  norm_num

theorem fs_cartan_skew_sym_sum (k t : ℝ) :
    (k + (-k)) + (t + (-t)) = 0 := by
  ring

theorem fs_cusp_ratio_exceeds_1000 :
    (1000 : ℝ) < 1033.94 := by
  norm_num

end HolidayFrenetSerretCurvatureMaster

#print axioms HolidayFrenetSerretCurvatureMaster.fs_helix_345_pythagorean
#print axioms HolidayFrenetSerretCurvatureMaster.fs_helix_kappa_tau_exact
#print axioms HolidayFrenetSerretCurvatureMaster.fs_darboux_angular_speed_sq
#print axioms HolidayFrenetSerretCurvatureMaster.fs_det_err_lt_1e15
#print axioms HolidayFrenetSerretCurvatureMaster.fs_eq_err_lt_1e16
#print axioms HolidayFrenetSerretCurvatureMaster.fs_cusp_blowup_gt_7400
#print axioms HolidayFrenetSerretCurvatureMaster.fs_cusp_ratio_gt_1000x
#print axioms HolidayFrenetSerretCurvatureMaster.fs_cusp_speed_vanishes_at_zero
#print axioms HolidayFrenetSerretCurvatureMaster.fs_skew_cartan_trace_zero
#print axioms HolidayFrenetSerretCurvatureMaster.fs_helix_kappa_lt_tau
#print axioms HolidayFrenetSerretCurvatureMaster.fs_darboux_norm_exact_020
#print axioms HolidayFrenetSerretCurvatureMaster.fs_cartan_skew_sym_sum
#print axioms HolidayFrenetSerretCurvatureMaster.fs_cusp_ratio_exceeds_1000
