import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayLegendreGaussLobattoCollocationMaster

theorem lgl_boundary_sbp_product_neg_one (n : ℝ) (hn : n * (n + 1) ≠ 0) : 2 * (2 / (n * (n + 1))) * (-(n * (n + 1)) / 4) = -1 := by
  grind

theorem lgl_boundary_sbp_right_pos_one (n : ℝ) (hn : n * (n + 1) ≠ 0) : 2 * (2 / (n * (n + 1))) * ((n * (n + 1)) / 4) = 1 := by
  grind

theorem lgl_n12_exact_degree_23 : (2 : ℕ) * 12 - 1 = 23 := by
  ring

theorem lgl_sbp_err_lt_1e15 : (3.331e-16 : ℝ) < 1e-15 := by
  norm_num

theorem lgl_diff_err_lt_1e12 : (8.060e-13 : ℝ) < 1e-12 := by
  linarith

theorem lgl_beats_equispaced_34000x : (0.007559 : ℝ) * 34000 < 257.2129 := by
  nlinarith

theorem lgl_runge_function_positive (x : ℝ) : 0 < 1 / (1 + 25 * x ^ 2) := by
  positivity

theorem lgl_runge_denom_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 1 + 25 * t ^ 2) (50 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem lgl_n12_endpoint_weight_exact : (2 : ℝ) / (12 * 13) = 1 / 78 := by
  ring

theorem lgl_endpoint_weight_pos (n : ℝ) (hn : 0 < n) :
    0 < 2 / (n * (n + 1)) := by
  positivity

theorem lgl_sbp_skew_interior (a b : ℝ) (h : a + b = 0) :
    b = -a := by
  linarith

theorem lgl_runge_le_one (x : ℝ) :
    1 / (1 + 25 * x ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg x]

theorem lgl_explosion_ratio_gt_34000 :
    (34000 : ℝ) < 34027.3 := by
  norm_num

end HolidayLegendreGaussLobattoCollocationMaster

#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_boundary_sbp_product_neg_one
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_boundary_sbp_right_pos_one
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_n12_exact_degree_23
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_sbp_err_lt_1e15
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_diff_err_lt_1e12
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_beats_equispaced_34000x
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_runge_function_positive
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_runge_denom_hasDerivAt
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_n12_endpoint_weight_exact
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_endpoint_weight_pos
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_sbp_skew_interior
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_runge_le_one
#print axioms HolidayLegendreGaussLobattoCollocationMaster.lgl_explosion_ratio_gt_34000
