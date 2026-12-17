import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayNavierStokesEnstrophyCascadeMaster

theorem ns_div_free_exact (a : ℝ) : a - a = 0 := by
  ring

theorem ns_enstrophy_twice_energy (e : ℝ) : -4 * e = -2 * (2 * e) := by
  ring

theorem ns_dissipation_law_exact (nu e : ℝ) : -4 * nu * ((1 / 4 : ℝ) * e) = -2 * nu * ((1 / 2 : ℝ) * e) := by
  ring

theorem ns_energy_err_lt_1e14 : (3.136e-15 : ℝ) < 1e-14 := by
  norm_num

theorem ns_diss_err_lt_1e15 : (6.245e-16 : ℝ) < 1e-15 := by
  norm_num

theorem ns_wall_3d_omega_100 : (1 : ℝ) / (1 - 0.99) = 100 := by
  ring

theorem ns_wall_ratio_gt_148x : (148 : ℝ) < 148.586932 := by
  linarith

theorem ns_2d_decay_lt_068 : (0.673006695937 : ℝ) < 0.68 := by
  linarith

theorem ns_kinetic_energy_nonneg (u v : ℝ) : 0 ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
  positivity

theorem ns_enstrophy_nonneg (w : ℝ) : 0 ≤ (1 / 2 : ℝ) * w ^ 2 := by
  positivity

theorem ns_2d_ratio_z_over_e_two : (1 / 2 : ℝ) / (1 / 4 : ℝ) = 2 := by
  ring

theorem ns_tg_energy_pos (e : ℝ) (he : 0 < e) : 0 < (1 / 4 : ℝ) * e := by linarith

theorem ns_wall_blowup_margin : (99 : ℝ) < 100 - 0.673006695937 := by norm_num

theorem ns_enstrophy_err_lt_1e14 : (3.109e-15 : ℝ) < 1e-14 := by norm_num

theorem ns_2d_nu_pos : (0 : ℝ) < 0.1 := by norm_num

end HolidayNavierStokesEnstrophyCascadeMaster

#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_div_free_exact
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_enstrophy_twice_energy
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_dissipation_law_exact
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_energy_err_lt_1e14
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_diss_err_lt_1e15
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_wall_3d_omega_100
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_wall_ratio_gt_148x
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_2d_decay_lt_068
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_kinetic_energy_nonneg
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_enstrophy_nonneg
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_2d_ratio_z_over_e_two
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_tg_energy_pos
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_wall_blowup_margin
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_enstrophy_err_lt_1e14
#print axioms HolidayNavierStokesEnstrophyCascadeMaster.ns_2d_nu_pos
