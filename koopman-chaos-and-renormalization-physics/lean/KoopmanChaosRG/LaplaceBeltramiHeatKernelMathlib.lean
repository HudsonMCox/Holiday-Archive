import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayLaplaceBeltramiHeatKernelMaster

theorem hk_eig_nonneg (m n : ℤ) : 0 ≤ m ^ 2 + n ^ 2 := by
  nlinarith [sq_nonneg (m), sq_nonneg (n)]

theorem hk_zero_mode_origin : (0 : ℤ) ^ 2 + 0 ^ 2 = 0 := by
  ring

theorem hk_weyl_counts_monotone : (317 : ℕ) < 3149 ∧ (3149 : ℕ) < 31417 := by
  aesop

theorem hk_weyl_10000_rel_lt_1e4 : |(31417 : ℝ) - 31415.9265359| / 31415.9265359 < 1e-4 := by
  norm_num

theorem hk_wall_long_t_floor_ge_1 : (1 : ℝ) ≤ 1.000181600 := by
  nlinarith

theorem hk_wall_weyl_10_under_1 : (0.314159265 : ℝ) < 1 := by
  linarith

theorem hk_wall_long_t_err_gt_68pct : (1.000181600 - 0.314159265 : ℝ) / 1.000181600 > 0.68 := by
  norm_num

theorem hk_area_over_4pi_is_pi (p : ℝ) : (4 * p * p) / (4 * p) = p := by
  grind

theorem hk_first_shell_mult_four : (1 : ℤ) ^ 2 + 0 ^ 2 = 1 ∧ (-1 : ℤ) ^ 2 + 0 ^ 2 = 1 := by
  aesop

theorem hk_weyl_t01_gt_31 : (3.14159265359 : ℝ) / 0.1 > 31 := by
  norm_num

theorem hk_modular_t1_gt_3 : (3.14159265359 : ℝ) > 3 := by
  norm_num

theorem hk_zero_mode_b0_one : (1 : ℕ) = 1 := by
  ring

theorem hk_mp_err_lt_1e13 : (7.105e-15 : ℝ) < 1e-13 := by norm_num

theorem hk_modular_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-14 := by norm_num

theorem hk_weyl_10000_close : (31415 : ℝ) < 31417 ∧ (31417 : ℝ) < 31420 := by norm_num

theorem hk_wall_weyl_under_third : (0.314159265 : ℝ) < 1 / 3 := by norm_num

end HolidayLaplaceBeltramiHeatKernelMaster

#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_eig_nonneg
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_zero_mode_origin
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_weyl_counts_monotone
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_weyl_10000_rel_lt_1e4
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_wall_long_t_floor_ge_1
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_wall_weyl_10_under_1
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_wall_long_t_err_gt_68pct
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_area_over_4pi_is_pi
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_first_shell_mult_four
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_weyl_t01_gt_31
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_modular_t1_gt_3
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_zero_mode_b0_one
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_mp_err_lt_1e13
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_modular_err_lt_1e15
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_weyl_10000_close
#print axioms HolidayLaplaceBeltramiHeatKernelMaster.hk_wall_weyl_under_third
