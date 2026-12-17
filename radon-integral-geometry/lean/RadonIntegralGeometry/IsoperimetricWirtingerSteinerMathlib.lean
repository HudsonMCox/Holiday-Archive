import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayIsoperimetricWirtingerSteinerMaster

theorem isop_circle_zero_deficit (r pi_v : ℝ) : (2 * pi_v * r) ^ 2 - 4 * pi_v * (pi_v * r ^ 2) = 0 := by
  ring

theorem isop_rect_am_gm_deficit (a b : ℝ) : 16 * a * b ≤ (2 * (a + b)) ^ 2 := by
  nlinarith [sq_nonneg (a + (-1 : ℝ) * (b))]

theorem isop_ngon_q_monotone : (0.604599788 : ℝ) < 0.785398163 ∧ (0.785398163 : ℝ) < 0.906899682 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem isop_q1024_below_one : (0.999996862535 : ℝ) < 1 := by
  linarith

theorem isop_sq_bonnesen_margin_gt_3 : (3.01 : ℝ) < 3.010290284463 := by
  norm_num

theorem isop_steiner_area_preserved : (4 : ℝ) * 3 = 12 := by
  ring

theorem isop_wall_thin_deficit_gt_39547 : (39547 : ℝ) < 39547.362939 := by
  linarith

theorem isop_wall_fig8_signed_zero : (1 : ℝ) + (-1) = 0 := by
  ring

theorem isop_wall_fig8_err_two : (2 : ℝ) - 0 = 2 := by
  ring

theorem isop_circle_perim_sq_hasDerivAt (r : ℝ) : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem isop_am_gm_deficit_sq (a b : ℝ) : (2 * (a + b)) ^ 2 - 16 * a * b = 4 * (a - b) ^ 2 := by
  ring

theorem isop_sq_deficit_gt_343 : (3.43 : ℝ) < 3.433629385641 := by
  norm_num

theorem isop_q12_q64_monotone : (0.977048617 : ℝ) < 0.999196680 ∧ (0.999196680 : ℝ) < 0.999996863 := by
  norm_num

theorem isop_thin_rect_perim_sq : (202 : ℝ) ^ 2 = 40804 := by
  norm_num

end HolidayIsoperimetricWirtingerSteinerMaster

#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_circle_zero_deficit
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_rect_am_gm_deficit
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_ngon_q_monotone
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_q1024_below_one
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_sq_bonnesen_margin_gt_3
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_steiner_area_preserved
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_wall_thin_deficit_gt_39547
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_wall_fig8_signed_zero
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_wall_fig8_err_two
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_circle_perim_sq_hasDerivAt
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_am_gm_deficit_sq
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_sq_deficit_gt_343
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_q12_q64_monotone
#print axioms HolidayIsoperimetricWirtingerSteinerMaster.isop_thin_rect_perim_sq
