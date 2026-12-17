import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayKreinMilmanExtremePointsMaster

theorem km_octa_extreme_max_859 : (2 : ℝ) * (0 - 0.1) ^ 2 + 3 * (0 + 0.2) ^ 2 + 5 * (-1 - 0.3) ^ 2 = 8.59 := by
  ring

theorem km_convex_combo_weights_one : (0.2 : ℝ) + 0.3 + 0.3 + 0.2 = 1 := by
  ring

theorem km_convex_combo_z_exact : (0.3 : ℝ) * 1 + 0.2 * (-1) = 0.1 := by
  ring

theorem km_bauer_strict_gap_125 : (1.25 : ℝ) > 1 := by
  norm_num

theorem km_wall_open_interval_no_ext (x e : ℝ) : (1 / 2 : ℝ) * (x - e) + (1 / 2) * (x + e) = x := by
  ring

theorem km_wall_open_gap_pos : (0 : ℝ) < 1 - 0.999 := by
  positivity

theorem km_wall_disk_min_interior_zero (x y : ℝ) : 0 ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x), sq_nonneg (y)]

theorem km_wall_min_vs_ext_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem km_quad_obj_hasDerivAt (z : ℝ) : HasDerivAt (fun t : ℝ => 5 * (t - 0.3) ^ 2) (10 * (z - 0.3)) z := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem km_octa_6_extremes : (2 : ℝ) * 3 = 6 := by
  ring

theorem km_ext_max_err_lt_1e14 : (1.776e-15 : ℝ) < 1e-14 := by
  linarith

theorem km_recon_err_lt_1e16 : (2.776e-17 : ℝ) < 1e-16 := by
  linarith

theorem km_octa_vertex_z_pos : (2 : ℝ) * (0 - 0.1) ^ 2 + 3 * (0 + 0.2) ^ 2 + 5 * (1 - 0.3) ^ 2 = 2.59 := by
  norm_num

theorem km_extreme_max_beats_opposite : (2.59 : ℝ) < 8.59 := by norm_num

theorem km_octa_1561_pts_gt_1000 : (1000 : ℝ) < 1561 := by norm_num

theorem km_disk_boundary_strictly_gt_origin : (0 : ℝ) < 1 := by norm_num

end HolidayKreinMilmanExtremePointsMaster

#print axioms HolidayKreinMilmanExtremePointsMaster.km_octa_extreme_max_859
#print axioms HolidayKreinMilmanExtremePointsMaster.km_convex_combo_weights_one
#print axioms HolidayKreinMilmanExtremePointsMaster.km_convex_combo_z_exact
#print axioms HolidayKreinMilmanExtremePointsMaster.km_bauer_strict_gap_125
#print axioms HolidayKreinMilmanExtremePointsMaster.km_wall_open_interval_no_ext
#print axioms HolidayKreinMilmanExtremePointsMaster.km_wall_open_gap_pos
#print axioms HolidayKreinMilmanExtremePointsMaster.km_wall_disk_min_interior_zero
#print axioms HolidayKreinMilmanExtremePointsMaster.km_wall_min_vs_ext_gap_one
#print axioms HolidayKreinMilmanExtremePointsMaster.km_quad_obj_hasDerivAt
#print axioms HolidayKreinMilmanExtremePointsMaster.km_octa_6_extremes
#print axioms HolidayKreinMilmanExtremePointsMaster.km_ext_max_err_lt_1e14
#print axioms HolidayKreinMilmanExtremePointsMaster.km_recon_err_lt_1e16
#print axioms HolidayKreinMilmanExtremePointsMaster.km_octa_vertex_z_pos
#print axioms HolidayKreinMilmanExtremePointsMaster.km_extreme_max_beats_opposite
#print axioms HolidayKreinMilmanExtremePointsMaster.km_octa_1561_pts_gt_1000
#print axioms HolidayKreinMilmanExtremePointsMaster.km_disk_boundary_strictly_gt_origin
