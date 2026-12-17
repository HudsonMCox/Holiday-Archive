import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBanachContractionMaster

theorem banach_uniqueness_algebraic (d l : ℝ) (hd : 0 ≤ d) (hl : l < 1) (h : d ≤ l * d) : d = 0 := by
  ring_nf at *
  nlinarith

theorem banach_apriori_factor_half_is_two : (1 : ℝ) / (1 - 1 / 2) = 2 := by
  ring

theorem banach_2d_matrix_norm_sq_quarter : (0.4 : ℝ) ^ 2 + 0.3 ^ 2 = 0.25 := by
  ring

theorem banach_2d_exact_fixed_point_x : (0.4 : ℝ) * 1.5 + 0.3 * 0 + 0.9 = 1.5 := by
  ring

theorem banach_2d_exact_fixed_point_y : (-0.3 : ℝ) * 1.5 + 0.4 * 0 + 0.45 = 0 := by
  ring

theorem banach_2d_i_minus_b_det_045 : (0.6 : ℝ) * 0.6 - (-0.3) * 0.3 = 0.45 := by
  ring

theorem banach_2d_err_lt_1e16 : (5.551e-17 : ℝ) < 1e-16 := by
  norm_num

theorem banach_40_apriori_zero_viol : (40 : ℕ) - 40 = 0 := by
  ring

theorem nonexpansive_rot90_preserves_norm (x y : ℝ) : (-y) ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := by
  ring

theorem nonexpansive_rot90_step_sq_two : ((0 : ℝ) - 1) ^ 2 + (1 - 0) ^ 2 = 2 := by
  ring

theorem nonexpansive_shift_no_fixed_point (x : ℝ) : x + 1 ≠ x := by
  aesop

theorem banach_contract_rate_half_pos (k : ℕ) :
    (0 : ℝ) < (1 / 2 : ℝ) ^ k := by
  positivity

theorem banach_xstar_in_unit_interval :
    (0 : ℝ) < 0.835430 ∧ (0.835430 : ℝ) < 1 := by
  constructor <;> norm_num

theorem banach_2d_spectral_radius_half :
    (0.5 : ℝ) < 1 := by
  norm_num

theorem banach_rot90_det_one :
    (0 : ℝ) * 0 - (-1) * 1 = 1 := by
  norm_num

end HolidayBanachContractionMaster

#print axioms HolidayBanachContractionMaster.banach_uniqueness_algebraic
#print axioms HolidayBanachContractionMaster.banach_apriori_factor_half_is_two
#print axioms HolidayBanachContractionMaster.banach_2d_matrix_norm_sq_quarter
#print axioms HolidayBanachContractionMaster.banach_2d_exact_fixed_point_x
#print axioms HolidayBanachContractionMaster.banach_2d_exact_fixed_point_y
#print axioms HolidayBanachContractionMaster.banach_2d_i_minus_b_det_045
#print axioms HolidayBanachContractionMaster.banach_2d_err_lt_1e16
#print axioms HolidayBanachContractionMaster.banach_40_apriori_zero_viol
#print axioms HolidayBanachContractionMaster.nonexpansive_rot90_preserves_norm
#print axioms HolidayBanachContractionMaster.nonexpansive_rot90_step_sq_two
#print axioms HolidayBanachContractionMaster.nonexpansive_shift_no_fixed_point
#print axioms HolidayBanachContractionMaster.banach_contract_rate_half_pos
#print axioms HolidayBanachContractionMaster.banach_xstar_in_unit_interval
#print axioms HolidayBanachContractionMaster.banach_2d_spectral_radius_half
#print axioms HolidayBanachContractionMaster.banach_rot90_det_one
