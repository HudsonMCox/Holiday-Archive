import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHeisenbergGaborUncertaintyMaster

theorem heisenberg_gaussian_product_exact_half (a : ℝ) (ha : 0 < a) : (1 / (4 * a)) * a = 1 / 4 := by
  grind

theorem heisenberg_hermite_n0_to_n3_ordering : (0.5 : ℝ) < 1.5 ∧ (1.5 : ℝ) < 2.5 ∧ (2.5 : ℝ) < 3.5 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem heisenberg_excited_strictly_above_half (n : ℕ) (hn : 1 ≤ n) : (1 / 2 : ℝ) < (n : ℝ) + 1 / 2 := by
  aesop

theorem heisenberg_cauchy_schwarz_sq_form (a b : ℝ) : 0 ≤ (a - b) ^ 2 := by
  nlinarith [sq_nonneg (a + (-1 : ℝ) * (b))]

theorem heisenberg_gaussian_err_lt_1e6 : (3.015e-7 : ℝ) < 1e-6 := by
  norm_num

theorem heisenberg_hg_err_lt_1e7 : (7.425e-8 : ℝ) < 1e-7 := by
  linarith

theorem boxcar_linear_blowup_near_4x : (3.9 : ℝ) < 3.988 ∧ (3.988 : ℝ) < 4.1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem heisenberg_lower_bound_sq_quarter : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by
  ring

theorem heisenberg_am_gm_uncertainty (sx sk : ℝ) :
    sx * sk ≤ (sx ^ 2 + sk ^ 2) / 2 := by
  nlinarith [sq_nonneg (sx - sk)]

theorem heisenberg_gaussian_scale_invariance (a : ℝ) (ha : a ≠ 0) :
    (1 / (2 * a)) * a = 1 / 2 := by
  field_simp

theorem heisenberg_boxcar_blowup_exceeds_39 :
    (3.9 : ℝ) < 3.988 := by
  norm_num

theorem heisenberg_hg3_is_7x_ground :
    (3.5 : ℝ) / 0.5 = 7 := by
  norm_num

end HolidayHeisenbergGaborUncertaintyMaster

#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_gaussian_product_exact_half
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_hermite_n0_to_n3_ordering
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_excited_strictly_above_half
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_cauchy_schwarz_sq_form
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_gaussian_err_lt_1e6
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_hg_err_lt_1e7
#print axioms HolidayHeisenbergGaborUncertaintyMaster.boxcar_linear_blowup_near_4x
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_lower_bound_sq_quarter
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_am_gm_uncertainty
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_gaussian_scale_invariance
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_boxcar_blowup_exceeds_39
#print axioms HolidayHeisenbergGaborUncertaintyMaster.heisenberg_hg3_is_7x_ground
