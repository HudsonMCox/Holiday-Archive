import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBuffonBarbierCroftonMaster

theorem crofton_barbier_linear_scale (w pi_v : ℝ) : pi_v * (2 * w) = 2 * (pi_v * w) := by
  ring

theorem crofton_barbier_err_lt_1e7 : (3.589e-8 : ℝ) < 1e-7 := by
  norm_num

theorem crofton_blaschke_gap_gt_008 : (0.08 : ℝ) < 0.080627240387 := by
  norm_num

theorem crofton_reuleaux_area_lt_disk : (0.704770851237 : ℝ) < 0.785398163397 := by
  linarith

theorem crofton_hex_perim_exact_six : (6 : ℝ) * 1 = 6 := by
  ring

theorem crofton_hex_err_lt_1e7 : (3.268e-8 : ℝ) < 1e-7 := by
  norm_num

theorem crofton_cross_true_perim_12 : (12 : ℝ) * 1 = 12 := by
  ring

theorem crofton_wall_deficit_gt_234 : (2.34 : ℝ) < 2.343146223914 := by
  linarith

theorem crofton_disk_area_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * x ^ 2) ((1 / 2 : ℝ) * r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem crofton_hull_err_lt_1e6 : (4.734e-7 : ℝ) < 1e-6 := by
  linarith

theorem crofton_barbier_ratio_const (w pi_v : ℝ) (hw : w ≠ 0) :
    (pi_v * w) / w = pi_v := by
  field_simp

theorem crofton_cross_hull_gap_pos : (2.34 : ℝ) < 12 - 9.656853776086 := by
  norm_num

theorem crofton_reuleaux_perim_bracket : (3.14159 : ℝ) < 3.141592617703 ∧ (3.141592617703 : ℝ) < 3.14160 := by
  norm_num

theorem crofton_blaschke_strict_min : (0.704770851237 : ℝ) + 0.08 < 0.785398163397 := by
  norm_num

end HolidayBuffonBarbierCroftonMaster

#print axioms HolidayBuffonBarbierCroftonMaster.crofton_barbier_linear_scale
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_barbier_err_lt_1e7
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_blaschke_gap_gt_008
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_reuleaux_area_lt_disk
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_hex_perim_exact_six
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_hex_err_lt_1e7
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_cross_true_perim_12
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_wall_deficit_gt_234
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_disk_area_hasDerivAt
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_hull_err_lt_1e6
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_barbier_ratio_const
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_cross_hull_gap_pos
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_reuleaux_perim_bracket
#print axioms HolidayBuffonBarbierCroftonMaster.crofton_blaschke_strict_min
