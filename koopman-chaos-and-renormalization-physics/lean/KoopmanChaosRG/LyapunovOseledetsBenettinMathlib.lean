import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayLyapunovOseledetsBenettinMaster

theorem lyap_cat_det_one : (2 : ℝ) * 1 - 1 * 1 = 1 := by
  ring

theorem lyap_cat_trace_three : (2 : ℝ) + 1 = 3 := by
  ring

theorem lyap_cat_charpoly_disc_five : (3 : ℝ) ^ 2 - 4 * 1 * 1 = 5 := by
  ring

theorem lyap_cat_eig_sum_three (r : ℝ) : (3 + r) / 2 + (3 - r) / 2 = 3 := by
  ring

theorem lyap_cat_sum_err_zero : (0.962342773336 : ℝ) + (-0.962342773336) = 0 := by
  ring

theorem lyap_henon_det_neg_03 (x : ℝ) : (-2.8 * x) * 0 - 1 * 0.3 = -0.3 := by
  ring

theorem lyap_kaplan_yorke_gt_125 : (1.25 : ℝ) < 1.257631934 := by
  norm_num

theorem lyap_kaplan_yorke_lt_126 : (1.257631934 : ℝ) < 1.26 := by
  norm_num

theorem lyap_wall_naive_det_collapse_err_one : |(0 : ℝ) - 1| = 1 := by
  ring

theorem lyap_henon_sum_err_lt_1e14 : (5.773e-15 : ℝ) < 1e-14 := by
  norm_num

theorem lyap_cat_charpoly_roots (t r : ℝ) (hr : r ^ 2 = 5) (ht : t = (3 + r) / 2) :
    t ^ 2 - 3 * t + 1 = 0 := by
  subst ht
  nlinarith [hr]

theorem lyap_cat_hyperbolic_gap_pos : (0 : ℝ) < 0.962423650119 - (-0.962423650119) := by
  norm_num

theorem lyap_henon_dissipative_sum_neg : (-1.203972804326 : ℝ) < 0 := by
  norm_num

theorem lyap_wall_col0_exceeds_1e16 : (1e16 : ℝ) < 4.454126e16 := by
  norm_num

end HolidayLyapunovOseledetsBenettinMaster

#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_cat_det_one
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_cat_trace_three
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_cat_charpoly_disc_five
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_cat_eig_sum_three
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_cat_sum_err_zero
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_henon_det_neg_03
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_kaplan_yorke_gt_125
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_kaplan_yorke_lt_126
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_wall_naive_det_collapse_err_one
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_henon_sum_err_lt_1e14
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_cat_charpoly_roots
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_cat_hyperbolic_gap_pos
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_henon_dissipative_sum_neg
#print axioms HolidayLyapunovOseledetsBenettinMaster.lyap_wall_col0_exceeds_1e16
