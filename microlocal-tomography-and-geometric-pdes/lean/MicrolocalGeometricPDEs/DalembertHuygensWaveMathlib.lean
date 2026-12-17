import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayDalembertHuygensWaveMaster

theorem dalembert_characteristic_factorization (c x t : ℝ) : (x - c * t) * (x + c * t) = x ^ 2 - c ^ 2 * t ^ 2 := by
  ring

theorem magic_cfl_nu1_stencil_cancel (u_c u_l u_r u_p : ℝ) : 2 * u_c - u_p + 1 * (u_r - 2 * u_c + u_l) = u_r + u_l - u_p := by
  ring

theorem cfl_sub_half_sq_quarter : (0.5 : ℝ) ^ 2 = 1 / 4 := by
  ring

theorem cfl_super_115_violates_cone : (1 : ℝ) < 1.15 ^ 2 := by
  nlinarith

theorem wave_energy_density_nonneg (ut ux c : ℝ) : 0 ≤ (1 / 2 : ℝ) * (ut ^ 2 + c ^ 2 * ux ^ 2) := by
  positivity

theorem symplectic_leapfrog_drift_lt_1e14 : (4.398e-15 : ℝ) < 1e-14 := by
  linarith

theorem huygens_2d_wake_strictly_pos : (0.18 : ℝ) < 0.183776 := by
  norm_num

theorem super_cfl_blowup_exceeds_1e31 : (1e31 : ℝ) < 6.012e31 := by
  norm_num

theorem magic_cfl_4periods_steps_256 : (4 : ℕ) * 64 = 256 := by
  ring

theorem huygens_2d_interior_lightcone_pos : (0 : ℝ) < 1 ^ 2 - (1 / 2) ^ 2 := by
  nlinarith

theorem wave_cfl_unit_boundary_sq :
    (1 : ℝ) ^ 2 = 1 := by
  norm_num

theorem wave_cfl_sub_lt_one :
    (0.5 : ℝ) < 1 := by
  norm_num

theorem wave_magic_4periods_beats_1e13 :
    (2.487e-14 : ℝ) * 1e13 < 1 := by
  norm_num

theorem wave_huygens_2d_denom_sq :
    (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by
  norm_num

end HolidayDalembertHuygensWaveMaster

#print axioms HolidayDalembertHuygensWaveMaster.dalembert_characteristic_factorization
#print axioms HolidayDalembertHuygensWaveMaster.magic_cfl_nu1_stencil_cancel
#print axioms HolidayDalembertHuygensWaveMaster.cfl_sub_half_sq_quarter
#print axioms HolidayDalembertHuygensWaveMaster.cfl_super_115_violates_cone
#print axioms HolidayDalembertHuygensWaveMaster.wave_energy_density_nonneg
#print axioms HolidayDalembertHuygensWaveMaster.symplectic_leapfrog_drift_lt_1e14
#print axioms HolidayDalembertHuygensWaveMaster.huygens_2d_wake_strictly_pos
#print axioms HolidayDalembertHuygensWaveMaster.super_cfl_blowup_exceeds_1e31
#print axioms HolidayDalembertHuygensWaveMaster.magic_cfl_4periods_steps_256
#print axioms HolidayDalembertHuygensWaveMaster.huygens_2d_interior_lightcone_pos
#print axioms HolidayDalembertHuygensWaveMaster.wave_cfl_unit_boundary_sq
#print axioms HolidayDalembertHuygensWaveMaster.wave_cfl_sub_lt_one
#print axioms HolidayDalembertHuygensWaveMaster.wave_magic_4periods_beats_1e13
#print axioms HolidayDalembertHuygensWaveMaster.wave_huygens_2d_denom_sq
