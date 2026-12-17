import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySteinerParallelOffsetFormulaMaster

theorem st_rect_area_12 : (4 : ℝ) * 3 = 12 := by
  ring

theorem st_rect_perim_14 : 2 * ((4 : ℝ) + 3) = 14 := by
  ring

theorem st_box_vol_24 : (2 : ℝ) * 3 * 4 = 24 := by
  ring

theorem st_box_surf_52 : 2 * ((2 : ℝ) * 3 + 2 * 4 + 3 * 4) = 52 := by
  ring

theorem st_box_edge_36 : 4 * ((2 : ℝ) + 3 + 4) = 36 := by
  ring

theorem st_box_octant_4_3 : (8 : ℝ) * (1 / 6) = 4 / 3 := by
  ring

theorem st_2d_poly_hasDerivAt (a l c r : ℝ) : HasDerivAt (fun t : ℝ => a + l * t + c * t ^ 2) (l + 2 * c * r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem st_second_diff_exact (a l c : ℝ) : (a + 2 * l + 4 * c) - 2 * (a + l + c) + a = 2 * c := by
  ring

theorem st_deriv_err_lt_1e8 : (3.683e-9 : ℝ) < 1e-8 := by
  norm_num

theorem st_wall_phantom_gt_827 : (8.274333882 : ℝ) > 8.27 := by
  norm_num

theorem st_wall_reflex_deficit_pos : (0.214601837 : ℝ) > 0.21 := by
  norm_num

theorem st_lshape_area_12 : (4 : ℝ) ^ 2 - 2 ^ 2 = 12 := by
  ring

theorem st_box_mean_width_9 : (36 : ℝ) / 4 = 9 := by norm_num

theorem st_lshape_perim_16 : (4 : ℝ) + 4 + 2 + 2 + 2 + 2 = 16 := by norm_num

theorem st_erosion_linear_neg20 : (4 : ℝ) + 8 * (-3) = -20 := by norm_num

theorem st_wall_l_pred_exceeds_exact : (30.926990817 : ℝ) < 31.141592654 := by norm_num

end HolidaySteinerParallelOffsetFormulaMaster

#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_rect_area_12
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_rect_perim_14
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_box_vol_24
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_box_surf_52
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_box_edge_36
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_box_octant_4_3
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_2d_poly_hasDerivAt
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_second_diff_exact
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_deriv_err_lt_1e8
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_wall_phantom_gt_827
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_wall_reflex_deficit_pos
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_lshape_area_12
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_box_mean_width_9
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_lshape_perim_16
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_erosion_linear_neg20
#print axioms HolidaySteinerParallelOffsetFormulaMaster.st_wall_l_pred_exceeds_exact
