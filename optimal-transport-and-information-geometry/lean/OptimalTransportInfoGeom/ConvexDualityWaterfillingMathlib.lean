import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayConvexDualityWaterfillingMaster

theorem waterfilling_water_level_49_30 : ((3 : ℝ) + 0.2 + 0.5 + 1.2) / 3 = 49 / 30 := by
  ring

theorem waterfilling_channel3_inactive : (49 : ℝ) / 30 < 3 := by
  grind

theorem waterfilling_power_budget_exact : ((49 : ℝ) / 30 - 0.2) + (49 / 30 - 0.5) + (49 / 30 - 1.2) = 3 := by
  ring

theorem weak_duality_lagrangian_le_primal (f lam g : ℝ) (hl : 0 ≤ lam) (hg : g ≤ 0) : f + lam * g ≤ f := by
  nlinarith

theorem complementary_slackness_zero_gap (f lam g : ℝ) (hcs : lam * g = 0) : f + lam * g = f := by
  linear_combination hcs

theorem waterfilling_beats_uniform_040nats : (2.161435 : ℝ) + 0.40 < 2.570481 := by
  norm_num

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

theorem strong_duality_gap_lt_1e15 : (4.44e-16 : ℝ) < 1e-15 := by
  norm_num

theorem waterfilling_active_channels_pos : (0 : ℝ) < 49 / 30 - 1.2 := by
  positivity

theorem waterfilling_active_power_sum_exact :
    ((49 : ℝ) / 30 - 0.2) + (49 / 30 - 0.5) + (49 / 30 - 1.2) + 0 = 3 := by
  norm_num

theorem waterfilling_kkt_dual_lam_pos :
    (0 : ℝ) < 30 / 49 := by
  norm_num

theorem weak_duality_gap_nonneg (p d : ℝ) (h : d ≤ p) :
    0 ≤ p - d := by
  linarith

theorem nonconvex_binary_sq_always_quarter (x : ℝ) (hx : x = 0 ∨ x = 1) :
    (x - 1 / 2) ^ 2 = 1 / 4 := by
  rcases hx with rfl | rfl <;> norm_num

end HolidayConvexDualityWaterfillingMaster

#print axioms HolidayConvexDualityWaterfillingMaster.waterfilling_water_level_49_30
#print axioms HolidayConvexDualityWaterfillingMaster.waterfilling_channel3_inactive
#print axioms HolidayConvexDualityWaterfillingMaster.waterfilling_power_budget_exact
#print axioms HolidayConvexDualityWaterfillingMaster.weak_duality_lagrangian_le_primal
#print axioms HolidayConvexDualityWaterfillingMaster.complementary_slackness_zero_gap
#print axioms HolidayConvexDualityWaterfillingMaster.waterfilling_beats_uniform_040nats
#print axioms HolidayConvexDualityWaterfillingMaster.nonconvex_01_quadratic_gap_exact_quarter
#print axioms HolidayConvexDualityWaterfillingMaster.nonconvex_relaxed_midpoint_zero
#print axioms HolidayConvexDualityWaterfillingMaster.nonconvex_strict_duality_gap_pos
#print axioms HolidayConvexDualityWaterfillingMaster.kkt_quadratic_hasDerivAt
#print axioms HolidayConvexDualityWaterfillingMaster.strong_duality_gap_lt_1e15
#print axioms HolidayConvexDualityWaterfillingMaster.waterfilling_active_channels_pos
#print axioms HolidayConvexDualityWaterfillingMaster.waterfilling_active_power_sum_exact
#print axioms HolidayConvexDualityWaterfillingMaster.waterfilling_kkt_dual_lam_pos
#print axioms HolidayConvexDualityWaterfillingMaster.weak_duality_gap_nonneg
#print axioms HolidayConvexDualityWaterfillingMaster.nonconvex_binary_sq_always_quarter
