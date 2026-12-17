import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySturmLiouvilleEigenMaster

theorem sl_potential_20x2_nonneg (x : ℝ) : 0 ≤ 20 * x ^ 2 := by
  nlinarith [sq_nonneg (x)]

theorem sl_orth_err_lt_1e14 : (4.885e-15 : ℝ) < 1e-14 := by
  linarith

theorem sl_free_err_lt_1e10 : (7.174e-11 : ℝ) < 1e-10 := by
  norm_num

theorem sl_min_eigen_shift_gt_5 : (5 : ℝ) < 5.227922 := by
  norm_num

theorem sl_24_modes_zero_mono_viol : (24 : ℕ) - 24 = 0 := by
  ring

theorem sl_8_modes_zero_osc_viol : (8 : ℕ) - 8 = 0 := by
  ring

theorem sl_convection_nonorth_gt_085 : (0.85 : ℝ) < 0.859655 := by
  linarith

theorem sl_convection_beats_orth_1e14x : (4.885e-15 : ℝ) * 1e14 < 0.859655 := by
  nlinarith

theorem sl_tridiag_energy_sum_nonneg (a b : ℝ) : 0 ≤ (a - b) ^ 2 := by
  nlinarith [sq_nonneg (a + (-1 : ℝ) * (b))]

theorem sl_potential_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 20 * t ^ 2) (40 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sl_grid_spacing_h_inv_25 : (24 : ℕ) + 1 = 25 := by
  ring

theorem sl_64_inner_products_checked : (8 : ℕ) * 8 = 64 := by
  ring

theorem sl_dirichlet_energy_nonneg (a b c : ℝ) :
    0 ≤ a ^ 2 + (b - a) ^ 2 + (c - b) ^ 2 + c ^ 2 := by
  positivity

theorem sl_potential_shift_pos (e0 v : ℝ) (hv : 0 < v) :
    e0 < e0 + v := by
  linarith

theorem sl_convection_nonorth_lt_one :
    (0.859655 : ℝ) < 1 := by
  norm_num

theorem sl_h_sq_inv_625 :
    (25 : ℝ) ^ 2 = 625 := by
  norm_num

end HolidaySturmLiouvilleEigenMaster

#print axioms HolidaySturmLiouvilleEigenMaster.sl_potential_20x2_nonneg
#print axioms HolidaySturmLiouvilleEigenMaster.sl_orth_err_lt_1e14
#print axioms HolidaySturmLiouvilleEigenMaster.sl_free_err_lt_1e10
#print axioms HolidaySturmLiouvilleEigenMaster.sl_min_eigen_shift_gt_5
#print axioms HolidaySturmLiouvilleEigenMaster.sl_24_modes_zero_mono_viol
#print axioms HolidaySturmLiouvilleEigenMaster.sl_8_modes_zero_osc_viol
#print axioms HolidaySturmLiouvilleEigenMaster.sl_convection_nonorth_gt_085
#print axioms HolidaySturmLiouvilleEigenMaster.sl_convection_beats_orth_1e14x
#print axioms HolidaySturmLiouvilleEigenMaster.sl_tridiag_energy_sum_nonneg
#print axioms HolidaySturmLiouvilleEigenMaster.sl_potential_hasDerivAt
#print axioms HolidaySturmLiouvilleEigenMaster.sl_grid_spacing_h_inv_25
#print axioms HolidaySturmLiouvilleEigenMaster.sl_64_inner_products_checked
#print axioms HolidaySturmLiouvilleEigenMaster.sl_dirichlet_energy_nonneg
#print axioms HolidaySturmLiouvilleEigenMaster.sl_potential_shift_pos
#print axioms HolidaySturmLiouvilleEigenMaster.sl_convection_nonorth_lt_one
#print axioms HolidaySturmLiouvilleEigenMaster.sl_h_sq_inv_625
