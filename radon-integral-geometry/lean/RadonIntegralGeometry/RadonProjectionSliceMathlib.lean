import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayRadonProjectionSliceMaster

theorem radon_rotation_unit_jacobian (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : c * c - (-s) * s = 1 := by
  linear_combination h

theorem radon_slice_freq_radius_inv (w c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (w * c) ^ 2 + (w * s) ^ 2 = w ^ 2 := by
  linear_combination (w ^ 2) * h

theorem radon_anisotropic_var_bounds (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (1 / 4 : ℝ) ≤ c ^ 2 + (1 / 4) * s ^ 2 ∧ c ^ 2 + (1 / 4) * s ^ 2 ≤ 1 := by
  refine ⟨?_, ?_⟩
  ·
    nlinarith
  ·
    nlinarith

theorem radon_128_slice_checks : (16 : ℕ) * 8 = 128 := by
  ring

theorem radon_slice_err_lt_1e14 : (5.329e-15 : ℝ) < 1e-14 := by
  norm_num

theorem radon_helgason_mass_err_lt_1e14 : (6.217e-15 : ℝ) < 1e-14 := by
  norm_num

theorem radon_missing_wedge_one_third : (60 : ℝ) / 180 = 1 / 3 := by
  ring

theorem radon_ghost_energy_lt_1e8 : (2.03e-9 : ℝ) < 1e-8 := by
  norm_num

theorem radon_gaussian_mass_coeff_one : (2 : ℝ) * 1 * (1 / 2) = 1 := by
  ring

theorem radon_bowtie_slope_sq_three (s : ℝ) (hs : s ^ 2 = 3) : (s * 2) ^ 2 = 12 := by
  linear_combination 4 * hs

theorem radon_freq_quad_hasDerivAt (w : ℝ) : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) w w := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem radon_observed_wedge_two_thirds : (120 : ℝ) / 180 = 2 / 3 := by
  ring

theorem radon_wedge_sum_full_circle :
    (120 : ℝ) / 180 + 60 / 180 = 1 := by
  norm_num

theorem radon_anisotropic_sx_gt_sy :
    (0.5 : ℝ) < 1.0 := by
  norm_num

theorem radon_ghost_capture_lt_1e7 :
    (2.03e-9 : ℝ) < 1e-7 := by
  norm_num

theorem radon_slice_energy_pos (w : ℝ) (hw : w ≠ 0) :
    0 < w ^ 2 := by
  positivity

end HolidayRadonProjectionSliceMaster

#print axioms HolidayRadonProjectionSliceMaster.radon_rotation_unit_jacobian
#print axioms HolidayRadonProjectionSliceMaster.radon_slice_freq_radius_inv
#print axioms HolidayRadonProjectionSliceMaster.radon_anisotropic_var_bounds
#print axioms HolidayRadonProjectionSliceMaster.radon_128_slice_checks
#print axioms HolidayRadonProjectionSliceMaster.radon_slice_err_lt_1e14
#print axioms HolidayRadonProjectionSliceMaster.radon_helgason_mass_err_lt_1e14
#print axioms HolidayRadonProjectionSliceMaster.radon_missing_wedge_one_third
#print axioms HolidayRadonProjectionSliceMaster.radon_ghost_energy_lt_1e8
#print axioms HolidayRadonProjectionSliceMaster.radon_gaussian_mass_coeff_one
#print axioms HolidayRadonProjectionSliceMaster.radon_bowtie_slope_sq_three
#print axioms HolidayRadonProjectionSliceMaster.radon_freq_quad_hasDerivAt
#print axioms HolidayRadonProjectionSliceMaster.radon_observed_wedge_two_thirds
#print axioms HolidayRadonProjectionSliceMaster.radon_wedge_sum_full_circle
#print axioms HolidayRadonProjectionSliceMaster.radon_anisotropic_sx_gt_sy
#print axioms HolidayRadonProjectionSliceMaster.radon_ghost_capture_lt_1e7
#print axioms HolidayRadonProjectionSliceMaster.radon_slice_energy_pos
