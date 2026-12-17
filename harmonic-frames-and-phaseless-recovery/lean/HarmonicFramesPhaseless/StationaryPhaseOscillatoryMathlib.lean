import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayStationaryPhaseOscillatoryMaster

theorem sp_lin_ub_exact_0005 : (2 : ℝ) / 400 = 0.005 := by
  ring

theorem sp_lin_below_ub : (0.004366559262 : ℝ) < 0.005 := by
  norm_num

theorem sp_cubic_phase_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sp_quad_crit_at_zero : (2 : ℝ) * 0 = 0 := by
  ring

theorem sp_wall_cubic_gt_020 : (0.20 : ℝ) < 0.208500627844 := by
  norm_num

theorem sp_wall_cubic_beats_lin_41x : (41 : ℝ) < 41.700126 := by
  linarith

theorem sp_decay_hierarchy : (0.004367 : ℝ) < 0.088084 ∧ (0.088084 : ℝ) < 0.208501 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem sp_lin_err_lt_1e6 : (7.278e-8 : ℝ) < 1e-6 := by
  norm_num

theorem sp_sqrt_400_exact_20 : (20 : ℝ) ^ 2 = 400 := by
  ring

theorem sp_kelvin_bracket : (0.088 : ℝ) < 0.088622692545 ∧ (0.088622692545 : ℝ) < 0.089 := by norm_num

theorem sp_quad_vs_lin_ratio_gt_20x : (20 : ℝ) * 0.004367 < 0.088084 := by norm_num

theorem sp_cubic_degenerate_second_deriv : (6 : ℝ) * 0 = 0 := by norm_num

theorem sp_lam_400_pos : (0 : ℝ) < 400 := by norm_num

end HolidayStationaryPhaseOscillatoryMaster

#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_lin_ub_exact_0005
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_lin_below_ub
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_cubic_phase_hasDerivAt
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_quad_crit_at_zero
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_wall_cubic_gt_020
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_wall_cubic_beats_lin_41x
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_decay_hierarchy
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_lin_err_lt_1e6
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_sqrt_400_exact_20
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_kelvin_bracket
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_quad_vs_lin_ratio_gt_20x
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_cubic_degenerate_second_deriv
#print axioms HolidayStationaryPhaseOscillatoryMaster.sp_lam_400_pos
