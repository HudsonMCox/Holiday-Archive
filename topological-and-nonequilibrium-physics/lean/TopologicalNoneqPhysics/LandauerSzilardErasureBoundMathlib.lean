import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayLandauerSzilardErasureBoundMaster

theorem ls_wqs_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-14 := by
  norm_num

theorem ls_bias_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-14 := by
  norm_num

theorem ls_landauer_bracket : (0.693 : ℝ) < 0.693147180560 ∧ (0.693147180560 : ℝ) < 0.694 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem ls_biased_lt_uniform : (0.562335144619 : ℝ) < 0.693147180560 := by
  linarith

theorem ls_sudden_mean_work_two : (1 / 2 : ℝ) * 0 + (1 / 2) * 4 = 2 := by
  ring

theorem ls_wall_diss_gt_132 : (2 : ℝ) - 0.674997 > 1.32 := by
  norm_num

theorem ls_gibbs_p1_quarter : (1 : ℝ) / (1 + 3) = 1 / 4 := by
  ring

theorem ls_jarz_avg_in_half_one : (0.5 : ℝ) < 0.509157819444 ∧ (0.509157819444 : ℝ) < 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem ls_zero_work_violates_landauer : (0 : ℝ) < 0.693147180560 := by
  positivity

theorem ls_bias_prob_sum_one : (1 / 4 : ℝ) + 3 / 4 = 1 := by
  ring

theorem ls_jarz_err_zero : (0 : ℝ) < 1e-15 := by norm_num

theorem ls_biased_pos : (0 : ℝ) < 0.562335144619 := by norm_num

theorem ls_sudden_diss_pos : (0 : ℝ) < 1.325003 := by norm_num

theorem ls_delta_f_lt_ln2 : (0.674997 : ℝ) < 0.693147180560 := by norm_num

end HolidayLandauerSzilardErasureBoundMaster

#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_wqs_err_lt_1e15
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_bias_err_lt_1e15
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_landauer_bracket
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_biased_lt_uniform
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_sudden_mean_work_two
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_wall_diss_gt_132
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_gibbs_p1_quarter
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_jarz_avg_in_half_one
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_zero_work_violates_landauer
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_bias_prob_sum_one
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_jarz_err_zero
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_biased_pos
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_sudden_diss_pos
#print axioms HolidayLandauerSzilardErasureBoundMaster.ls_delta_f_lt_ln2
