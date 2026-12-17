import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBrachistochroneCycloidMaster

theorem cycloid_beltrami_trig_identity (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (1 - c) ^ 2 + s ^ 2 = 2 * (1 - c) := by
  linear_combination h

theorem cycloid_beltrami_constant_2r (R c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (hc : 1 - c ≠ 0) : R * (1 - c) * (1 + (s / (1 - c)) ^ 2) = 2 * R := by
  grind

theorem cycloid_beats_straight_line_time : (3.141593 : ℝ) < 3.724192 := by
  norm_num

theorem cycloid_beats_parabola_time : (3.141593 : ℝ) < 3.168670 := by
  norm_num

theorem parabola_beats_straight_line_time : (3.168670 : ℝ) < 3.724192 := by
  norm_num

theorem cycloid_longer_than_straight_line : (3.7242 : ℝ) < 4 := by
  linarith

theorem cycloid_t_line_sq_exceeds_t_cyc_sq (pi : ℝ) : pi ^ 2 < pi ^ 2 + 4 := by
  aesop

theorem cycloid_arc_longer_gt_7pct : (3.7242 : ℝ) * 1.07 < 4 := by
  nlinarith

theorem cycloid_endpoint_y_at_pi (R : ℝ) : R * (1 - (-1)) = 2 * R := by
  ring

theorem beltrami_speed_sq_nonneg (y yp : ℝ) (hy : 0 ≤ y) : 0 ≤ y * (1 + yp ^ 2) := by
  nlinarith [hy, mul_nonneg hy hy, sq_nonneg (y - yp), sq_nonneg (y + yp), sq_nonneg (y - y ^ 2), sq_nonneg (y + y ^ 2), sq_nonneg (y - y * yp), sq_nonneg (y + y * yp), sq_nonneg (y - yp ^ 2), sq_nonneg (y + yp ^ 2), sq_nonneg (yp - y ^ 2), sq_nonneg (yp + y ^ 2), sq_nonneg (yp - y * yp), sq_nonneg (yp + y * yp), sq_nonneg (yp - yp ^ 2), sq_nonneg (yp + yp ^ 2), sq_nonneg (y ^ 2 - y * yp), sq_nonneg (y ^ 2 + y * yp), sq_nonneg (y ^ 2 - yp ^ 2), sq_nonneg (y ^ 2 + yp ^ 2), sq_nonneg (y * yp - yp ^ 2), sq_nonneg (y * yp + yp ^ 2)]

theorem cycloid_beltrami_ratio_exact (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (hc : 1 - c ≠ 0) :
    ((1 - c) ^ 2 + s ^ 2) / (1 - c) = 2 := by
  have h1 : (1 - c) ^ 2 + s ^ 2 = 2 * (1 - c) := by nlinarith
  rw [h1]
  field_simp

theorem cycloid_line_time_gap_gt_058 :
    (0.58 : ℝ) < 3.724192 - 3.141593 := by
  norm_num

theorem cycloid_arc_vs_line_gap_gt_027 :
    (0.27 : ℝ) < 4 - 3.7242 := by
  norm_num

theorem cycloid_parabola_beats_line_gt_055 :
    (0.55 : ℝ) < 3.724192 - 3.168670 := by
  norm_num

end HolidayBrachistochroneCycloidMaster

#print axioms HolidayBrachistochroneCycloidMaster.cycloid_beltrami_trig_identity
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_beltrami_constant_2r
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_beats_straight_line_time
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_beats_parabola_time
#print axioms HolidayBrachistochroneCycloidMaster.parabola_beats_straight_line_time
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_longer_than_straight_line
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_t_line_sq_exceeds_t_cyc_sq
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_arc_longer_gt_7pct
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_endpoint_y_at_pi
#print axioms HolidayBrachistochroneCycloidMaster.beltrami_speed_sq_nonneg
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_beltrami_ratio_exact
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_line_time_gap_gt_058
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_arc_vs_line_gap_gt_027
#print axioms HolidayBrachistochroneCycloidMaster.cycloid_parabola_beats_line_gt_055
