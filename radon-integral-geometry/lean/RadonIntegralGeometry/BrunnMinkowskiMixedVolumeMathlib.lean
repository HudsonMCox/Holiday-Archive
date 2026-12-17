import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBrunnMinkowskiMixedVolumeMaster

theorem bm_mixed_area_17_2 : ((4 : ℝ) * 4 + 1 * 1) / 2 = 17 / 2 := by
  ring

theorem bm_af_gap_225_4 : (17 / 2 : ℝ) ^ 2 - 4 * 4 = 225 / 4 := by
  ring

theorem bm_minkowski_area_poly (t : ℝ) : (4 - 3 * t) * (1 + 3 * t) = (1 - t) ^ 2 * 4 + 2 * t * (1 - t) * (17 / 2) + t ^ 2 * 4 := by
  ring

theorem bm_mid_area_25_4 : (4 - 3 * (1 / 2 : ℝ)) * (1 + 3 * (1 / 2)) = 25 / 4 := by
  ring

theorem bm_mid_surplus_half : (5 / 2 : ℝ) - 2 = 1 / 2 := by
  ring

theorem bm_homothetic_af_zero : (((4 : ℝ) * 2 + 1 * 8) / 2) ^ 2 - 4 * 16 = 0 := by
  ring

theorem bm_wall_unrooted_deficit_neg1 : (2 : ℝ) ^ 2 - ((1 / 2 : ℝ) * 1 + (1 / 2) * 9) = -1 := by
  ring

theorem bm_wall_rooted_equality : (2 : ℝ) = (1 / 2 : ℝ) * 1 + (1 / 2) * 3 := by
  ring

theorem bm_3d_mid_vol_2025 : (9 / 2 : ℝ) * (9 / 2) * 1 = 81 / 4 := by
  ring

theorem bm_area_quad_hasDerivAt (t : ℝ) : HasDerivAt (fun x : ℝ => 4 + 9 * x - 9 * x ^ 2) (9 - 18 * t) t := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem bm_af_general_rects (a b c d : ℝ) : ((a * d + b * c) / 2) ^ 2 - (a * b) * (c * d) = ((a * d - b * c) / 2) ^ 2 := by
  ring

theorem bm_af_gap_pos : (0 : ℝ) < 225 / 4 := by norm_num

theorem bm_3d_surplus_gt_072 : (0.725680889 : ℝ) > 0.72 := by norm_num

theorem bm_area_max_at_half : (9 : ℝ) - 18 * (1 / 2) = 0 := by norm_num

theorem bm_wall_unrooted_strictly_lt : (4 : ℝ) < 5 := by norm_num

end HolidayBrunnMinkowskiMixedVolumeMaster

#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_mixed_area_17_2
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_af_gap_225_4
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_minkowski_area_poly
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_mid_area_25_4
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_mid_surplus_half
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_homothetic_af_zero
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_wall_unrooted_deficit_neg1
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_wall_rooted_equality
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_3d_mid_vol_2025
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_area_quad_hasDerivAt
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_af_general_rects
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_af_gap_pos
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_3d_surplus_gt_072
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_area_max_at_half
#print axioms HolidayBrunnMinkowskiMixedVolumeMaster.bm_wall_unrooted_strictly_lt
