import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.RieszThorinMarcinkiewicz

theorem rt_conjugate_43_4_sum_one : (3 / 4 : ℝ) + 1 / 4 = 1 := by
  ring

theorem rt_midpoint_theta_half : (1 / 2 : ℝ) * 1 + (1 / 2) * (1 / 2) = 3 / 4 := by
  ring

theorem rt_geom_mean_quarter_one_half : (1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ) * 1 := by
  ring

theorem rt_l1_linf_bound_quarter : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by
  ring

theorem rt_schur_am_gm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (a - b) ^ 2 := by
  nlinarith [sq_nonneg (a + (-1 : ℝ) * (b)), ha, mul_nonneg ha ha, mul_nonneg ha hb, hb, mul_nonneg hb hb]

theorem rt_wall_p4_q43_ratio_two : (8 : ℝ) / 4 = 2 := by
  ring

theorem rt_wall_n16_fourth_root_two : (2 : ℝ) ^ 4 = 16 := by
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

end NoncommutativeNonlocal.RieszThorinMarcinkiewicz

#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_conjugate_43_4_sum_one
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_midpoint_theta_half
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_geom_mean_quarter_one_half
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_l1_linf_bound_quarter
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_schur_am_gm
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_wall_p4_q43_ratio_two
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_wall_n16_fourth_root_two
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_schur_bound_six
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_midpoint_conjugate_pair
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_log_convex_midpoint_half
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_wall_p4_q43_exact_two
#print axioms NoncommutativeNonlocal.RieszThorinMarcinkiewicz.rt_schur_product_36
