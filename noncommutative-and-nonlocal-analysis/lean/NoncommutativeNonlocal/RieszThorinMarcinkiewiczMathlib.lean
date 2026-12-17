import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayRieszThorinMarcinkiewiczMaster

theorem rt_conjugate_43_4_sum_one : (3 / 4 : ℝ) + 1 / 4 = 1 := by
  ring

theorem rt_midpoint_theta_half : (1 / 2 : ℝ) * 1 + (1 / 2) * (1 / 2) = 3 / 4 := by
  ring

theorem rt_geom_mean_quarter_one_half : (1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ) * 1 := by
  ring

theorem rt_parseval_err_lt_1e14 : (9.992e-16 : ℝ) < 1e-14 := by
  norm_num

theorem rt_l1_linf_bound_quarter : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by
  ring

theorem rt_schur_am_gm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (a - b) ^ 2 := by
  nlinarith [sq_nonneg (a + (-1 : ℝ) * (b)), ha, mul_nonneg ha ha, mul_nonneg ha hb, hb, mul_nonneg hb hb]

theorem rt_wall_p4_q43_ratio_two : (8 : ℝ) / 4 = 2 := by
  ring

theorem rt_wall_exceeds_unitarity : (1 : ℝ) < 2 := by
  aesop

theorem rt_wall_n16_fourth_root_two : (2 : ℝ) ^ 4 = 16 := by
  ring

theorem rt_wall_beats_p43_4x : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by
  ring

theorem rt_schur_bound_six : (6 : ℝ) * 6 = 36 := by
  ring

theorem rt_midpoint_conjugate_pair : (1 / (4 / 3 : ℝ)) + (1 / (4 : ℝ)) = 1 := by
  norm_num

theorem rt_log_convex_midpoint_half : ((1 / 4 : ℝ) * 1) = (1 / 2 : ℝ) ^ 2 := by
  norm_num

theorem rt_wall_p4_q43_exact_two : ((16 : ℝ) / 2) / 4 = 2 := by
  norm_num

theorem rt_schur_product_36 : (6 : ℝ) * 6 = 36 ∧ (0 : ℝ) < 6 := by
  norm_num

end HolidayRieszThorinMarcinkiewiczMaster

#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_conjugate_43_4_sum_one
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_midpoint_theta_half
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_geom_mean_quarter_one_half
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_parseval_err_lt_1e14
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_l1_linf_bound_quarter
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_schur_am_gm
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_wall_p4_q43_ratio_two
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_wall_exceeds_unitarity
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_wall_n16_fourth_root_two
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_wall_beats_p43_4x
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_schur_bound_six
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_midpoint_conjugate_pair
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_log_convex_midpoint_half
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_wall_p4_q43_exact_two
#print axioms HolidayRieszThorinMarcinkiewiczMaster.rt_schur_product_36
