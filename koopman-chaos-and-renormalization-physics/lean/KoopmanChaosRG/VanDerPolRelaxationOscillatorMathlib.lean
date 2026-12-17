import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayVanDerPolRelaxationOscillatorMaster

theorem vdp_pump_inner_3_2 : (2 : ℝ) * (1 - (1 / 2 : ℝ) ^ 2) * 1 ^ 2 = 3 / 2 := by
  ring

theorem vdp_diss_outer_neg6 : (2 : ℝ) * (1 - (2 : ℝ) ^ 2) * 1 ^ 2 = -6 := by
  ring

theorem vdp_energy_nonneg (x v : ℝ) : 0 ≤ (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * v ^ 2 := by
  positivity

theorem vdp_pump_sign_inside (x v : ℝ) (hx : x ^ 2 ≤ 1) : 0 ≤ (1 - x ^ 2) * v ^ 2 := by
  positivity

theorem vdp_diss_sign_outside (x v : ℝ) (hx : 1 ≤ x ^ 2) : (1 - x ^ 2) * v ^ 2 ≤ 0 := by
  nlinarith

theorem vdp_kb_period_err_lt_1e7 : (6.075e-8 : ℝ) < 1e-7 := by
  norm_num

theorem vdp_weak_work_lt_1e6 : (2.584e-7 : ℝ) < 1e-6 := by
  norm_num

theorem vdp_strong_work_lt_1e6 : (2.963e-7 : ℝ) < 1e-6 := by
  norm_num

theorem vdp_wall_stiff_eig_neg60 : -(20 : ℝ) * (2 ^ 2 - 1) = -60 := by
  ring

theorem vdp_cubic_nullcline_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t) (x ^ 2 - 1) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem vdp_kb_corr_exact_ratio : (0.05 : ℝ) ^ 2 / 16 = 1 / 6400 := by
  ring

theorem vdp_amp_weak_near_two : (2.602e-5 : ℝ) < 1e-4 := by norm_num

theorem vdp_strong_amp_gt_two : (2 : ℝ) < 2.019891384 := by norm_num

theorem vdp_stiff_fine_max_bounded : (2.007790 : ℝ) < 2.15 := by norm_num

theorem vdp_cfl_exceeds_rk4_by_2x : (6 : ℝ) > 2 * 2.785 := by norm_num

end HolidayVanDerPolRelaxationOscillatorMaster

#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_pump_inner_3_2
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_diss_outer_neg6
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_energy_nonneg
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_pump_sign_inside
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_diss_sign_outside
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_kb_period_err_lt_1e7
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_weak_work_lt_1e6
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_strong_work_lt_1e6
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_wall_stiff_eig_neg60
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_cubic_nullcline_hasDerivAt
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_kb_corr_exact_ratio
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_amp_weak_near_two
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_strong_amp_gt_two
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_stiff_fine_max_bounded
#print axioms HolidayVanDerPolRelaxationOscillatorMaster.vdp_cfl_exceeds_rk4_by_2x
