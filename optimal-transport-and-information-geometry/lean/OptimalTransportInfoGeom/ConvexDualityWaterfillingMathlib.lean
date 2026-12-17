import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.ConvexDualityWaterfilling

theorem waterfilling_channel3_inactive : (49 : ℝ) / 30 < 3 := by
  grind

theorem weak_duality_lagrangian_le_primal (f lam g : ℝ) (hl : 0 ≤ lam) (hg : g ≤ 0) : f + lam * g ≤ f := by
  nlinarith

theorem complementary_slackness_zero_gap (f lam g : ℝ) (hcs : lam * g = 0) : f + lam * g = f := by
  linear_combination hcs

theorem nonconvex_01_quadratic_gap_exact_quarter : ((0 : ℝ) - 1 / 2) ^ 2 = 1 / 4 ∧ ((1 : ℝ) - 1 / 2) ^ 2 = 1 / 4 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem nonconvex_relaxed_midpoint_zero : ((1 / 2 : ℝ) - 1 / 2) ^ 2 = 0 := by
  ring

theorem nonconvex_strict_duality_gap_pos : (0 : ℝ) < 1 / 4 - 0 := by
  aesop

theorem kkt_quadratic_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem waterfilling_kkt_dual_lam_pos :
    (0 : ℝ) < 30 / 49 := by
  norm_num

theorem weak_duality_gap_nonneg (p d : ℝ) (h : d ≤ p) :
    0 ≤ p - d := by
  linarith

theorem nonconvex_binary_sq_always_quarter (x : ℝ) (hx : x = 0 ∨ x = 1) :
    (x - 1 / 2) ^ 2 = 1 / 4 := by
  rcases hx with rfl | rfl <;> norm_num

end OptimalTransportInfoGeom.ConvexDualityWaterfilling

#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.waterfilling_channel3_inactive
#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.weak_duality_lagrangian_le_primal
#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.complementary_slackness_zero_gap
#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.nonconvex_01_quadratic_gap_exact_quarter
#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.nonconvex_relaxed_midpoint_zero
#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.nonconvex_strict_duality_gap_pos
#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.kkt_quadratic_hasDerivAt
#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.waterfilling_kkt_dual_lam_pos
#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.weak_duality_gap_nonneg
#print axioms OptimalTransportInfoGeom.ConvexDualityWaterfilling.nonconvex_binary_sq_always_quarter
