import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.SantaloIntegralGeometry

theorem san_square_mahler_eight : (4 : ℝ) * 2 = 8 := by
  ring

theorem san_cube3_mahler_32_3 : (8 : ℝ) * (4 / 3) = 32 / 3 := by
  ring

theorem san_sl2_shear_det_one : (3 : ℝ) * 1 - 2 * 1 = 1 := by
  ring

theorem san_wall_shifted_exact_800_19 : (8 : ℝ) / (1 - (9 / 10 : ℝ) ^ 2) = 800 / 19 := by
  ring

theorem san_shift_denom_pos : (0 : ℝ) < 1 - (9 / 10 : ℝ) ^ 2 := by
  nlinarith

theorem san_4096gon_verts : (2 : ℕ) ^ 12 = 4096 := by
  ring

theorem san_shifted_c0_recovers_8 : (8 : ℝ) / (1 - (0 : ℝ) ^ 2) = 8 := by norm_num

end RadonIntegralGeometry.SantaloIntegralGeometry

#print axioms RadonIntegralGeometry.SantaloIntegralGeometry.san_square_mahler_eight
#print axioms RadonIntegralGeometry.SantaloIntegralGeometry.san_cube3_mahler_32_3
#print axioms RadonIntegralGeometry.SantaloIntegralGeometry.san_sl2_shear_det_one
#print axioms RadonIntegralGeometry.SantaloIntegralGeometry.san_wall_shifted_exact_800_19
#print axioms RadonIntegralGeometry.SantaloIntegralGeometry.san_shift_denom_pos
#print axioms RadonIntegralGeometry.SantaloIntegralGeometry.san_4096gon_verts
#print axioms RadonIntegralGeometry.SantaloIntegralGeometry.san_shifted_c0_recovers_8
