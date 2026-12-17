import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHahnBanachSeparationConeMaster

theorem hb_subspace_match_exact (a b : ℝ) : 1 * a + 1 * a + (-1) * b + (-1) * b = 2 * a - 2 * b := by
  ring

theorem hb_unit_normal_345 : ((3 : ℝ) / 5) ^ 2 + (4 / 5) ^ 2 = 1 := by
  ring

theorem hb_center_proj_five : (3 / 5 : ℝ) * 3 + (4 / 5) * 4 = 5 := by
  ring

theorem hb_strict_sep_margin_three : (5 : ℝ) - 1 - 1 = 3 := by
  ring

theorem hb_margin_err_lt_1e5 : (5.156e-6 : ℝ) < 1e-5 := by
  norm_num

theorem hb_wall_nonconvex_annulus_neg3 : (-3 : ℝ) < 0 := by
  aesop

theorem hb_wall_lhalf_e1_plus_e2_four : ((1 : ℝ) + 1) ^ 2 = 4 := by
  ring

theorem hb_wall_lhalf_triangle_viol_two : (4 : ℝ) - (1 + 1) = 2 := by
  ring

theorem hb_dual_inf_norm_one : max (|(1 : ℝ)|) (|(-1 : ℝ)|) = 1 := by
  aesop

theorem hb_midpoint_origin_in_hull (x y : ℝ) : (1 / 2 : ℝ) * x + (1 / 2) * (-x) = 0 ∧ (1 / 2 : ℝ) * y + (1 / 2) * (-y) = 0 := by
  aesop

theorem hb_l1_norm_preservation_exact : |(1 : ℝ) - 1| = 0 := by
  ring

theorem hb_ball_dist_five : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by norm_num

theorem hb_sep_midpoint_5_2 : ((1 : ℝ) + 4) / 2 = 5 / 2 := by norm_num

theorem hb_lhalf_ratio_double : (4 : ℝ) / (1 + 1) = 2 := by norm_num

theorem hb_subspace_eval_1_neg1 : (2 : ℝ) * 1 - 2 * (-1) = 4 := by norm_num

end HolidayHahnBanachSeparationConeMaster

#print axioms HolidayHahnBanachSeparationConeMaster.hb_subspace_match_exact
#print axioms HolidayHahnBanachSeparationConeMaster.hb_unit_normal_345
#print axioms HolidayHahnBanachSeparationConeMaster.hb_center_proj_five
#print axioms HolidayHahnBanachSeparationConeMaster.hb_strict_sep_margin_three
#print axioms HolidayHahnBanachSeparationConeMaster.hb_margin_err_lt_1e5
#print axioms HolidayHahnBanachSeparationConeMaster.hb_wall_nonconvex_annulus_neg3
#print axioms HolidayHahnBanachSeparationConeMaster.hb_wall_lhalf_e1_plus_e2_four
#print axioms HolidayHahnBanachSeparationConeMaster.hb_wall_lhalf_triangle_viol_two
#print axioms HolidayHahnBanachSeparationConeMaster.hb_dual_inf_norm_one
#print axioms HolidayHahnBanachSeparationConeMaster.hb_midpoint_origin_in_hull
#print axioms HolidayHahnBanachSeparationConeMaster.hb_l1_norm_preservation_exact
#print axioms HolidayHahnBanachSeparationConeMaster.hb_ball_dist_five
#print axioms HolidayHahnBanachSeparationConeMaster.hb_sep_midpoint_5_2
#print axioms HolidayHahnBanachSeparationConeMaster.hb_lhalf_ratio_double
#print axioms HolidayHahnBanachSeparationConeMaster.hb_subspace_eval_1_neg1
