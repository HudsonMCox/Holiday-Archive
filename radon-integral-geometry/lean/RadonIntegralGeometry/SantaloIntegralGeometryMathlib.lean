import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySantaloIntegralGeometryMaster

theorem san_square_mahler_eight : (4 : ℝ) * 2 = 8 := by
  ring

theorem san_cube3_mahler_32_3 : (8 : ℝ) * (4 / 3) = 32 / 3 := by
  ring

theorem san_sl2_shear_det_one : (3 : ℝ) * 1 - 2 * 1 = 1 := by
  ring

theorem san_hex_between_sq_and_disk : (8 : ℝ) < 9 ∧ (9 : ℝ) < 9.869604401089 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem san_disk_err_lt_1e5 : (1.935e-6 : ℝ) < 1e-5 := by
  linarith

theorem san_wall_shifted_exact_800_19 : (8 : ℝ) / (1 - (9 / 10 : ℝ) ^ 2) = 800 / 19 := by
  ring

theorem san_wall_exceeds_santalo_4x : (800 : ℝ) / 19 > 4 * 9.87 := by
  nlinarith

theorem san_3d_ball_beats_cube : (32 : ℝ) / 3 < 17.545963 := by
  norm_num

theorem san_shift_denom_pos : (0 : ℝ) < 1 - (9 / 10 : ℝ) ^ 2 := by
  nlinarith

theorem san_mahler_2d_gap_pos : (9.869604401089 : ℝ) - 8 > 1.86 := by
  linarith

theorem san_4096gon_verts : (2 : ℕ) ^ 12 = 4096 := by
  ring

theorem san_wall_ratio_gt_426 : (42.105263158 : ℝ) / 9.869604401089 > 4.26 := by norm_num

theorem san_3d_santalo_gap_gt_68 : (17.545963 : ℝ) - 32 / 3 > 6.87 := by norm_num

theorem san_mahler_2d_sq_lt_hex : (8 : ℝ) < 9 := by norm_num

theorem san_shifted_c0_recovers_8 : (8 : ℝ) / (1 - (0 : ℝ) ^ 2) = 8 := by norm_num

end HolidaySantaloIntegralGeometryMaster

#print axioms HolidaySantaloIntegralGeometryMaster.san_square_mahler_eight
#print axioms HolidaySantaloIntegralGeometryMaster.san_cube3_mahler_32_3
#print axioms HolidaySantaloIntegralGeometryMaster.san_sl2_shear_det_one
#print axioms HolidaySantaloIntegralGeometryMaster.san_hex_between_sq_and_disk
#print axioms HolidaySantaloIntegralGeometryMaster.san_disk_err_lt_1e5
#print axioms HolidaySantaloIntegralGeometryMaster.san_wall_shifted_exact_800_19
#print axioms HolidaySantaloIntegralGeometryMaster.san_wall_exceeds_santalo_4x
#print axioms HolidaySantaloIntegralGeometryMaster.san_3d_ball_beats_cube
#print axioms HolidaySantaloIntegralGeometryMaster.san_shift_denom_pos
#print axioms HolidaySantaloIntegralGeometryMaster.san_mahler_2d_gap_pos
#print axioms HolidaySantaloIntegralGeometryMaster.san_4096gon_verts
#print axioms HolidaySantaloIntegralGeometryMaster.san_wall_ratio_gt_426
#print axioms HolidaySantaloIntegralGeometryMaster.san_3d_santalo_gap_gt_68
#print axioms HolidaySantaloIntegralGeometryMaster.san_mahler_2d_sq_lt_hex
#print axioms HolidaySantaloIntegralGeometryMaster.san_shifted_c0_recovers_8
