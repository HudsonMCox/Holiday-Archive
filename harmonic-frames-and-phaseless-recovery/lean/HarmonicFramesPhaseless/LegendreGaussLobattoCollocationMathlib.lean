import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.LegendreGaussLobattoCollocation

theorem lgl_boundary_sbp_product_neg_one (n : ℝ) (hn : n * (n + 1) ≠ 0) : 2 * (2 / (n * (n + 1))) * (-(n * (n + 1)) / 4) = -1 := by
  grind

theorem lgl_boundary_sbp_right_pos_one (n : ℝ) (hn : n * (n + 1) ≠ 0) : 2 * (2 / (n * (n + 1))) * ((n * (n + 1)) / 4) = 1 := by
  grind

theorem lgl_n12_exact_degree_23 : (2 : ℕ) * 12 - 1 = 23 := by
  ring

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

end HarmonicFramesPhaseless.LegendreGaussLobattoCollocation

#print axioms HarmonicFramesPhaseless.LegendreGaussLobattoCollocation.lgl_boundary_sbp_product_neg_one
#print axioms HarmonicFramesPhaseless.LegendreGaussLobattoCollocation.lgl_boundary_sbp_right_pos_one
#print axioms HarmonicFramesPhaseless.LegendreGaussLobattoCollocation.lgl_n12_exact_degree_23
#print axioms HarmonicFramesPhaseless.LegendreGaussLobattoCollocation.lgl_runge_function_positive
#print axioms HarmonicFramesPhaseless.LegendreGaussLobattoCollocation.lgl_runge_denom_hasDerivAt
#print axioms HarmonicFramesPhaseless.LegendreGaussLobattoCollocation.lgl_n12_endpoint_weight_exact
#print axioms HarmonicFramesPhaseless.LegendreGaussLobattoCollocation.lgl_endpoint_weight_pos
#print axioms HarmonicFramesPhaseless.LegendreGaussLobattoCollocation.lgl_sbp_skew_interior
#print axioms HarmonicFramesPhaseless.LegendreGaussLobattoCollocation.lgl_runge_le_one
