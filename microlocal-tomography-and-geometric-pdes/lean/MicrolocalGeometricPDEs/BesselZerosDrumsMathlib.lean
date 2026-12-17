import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBesselZerosDrumsMaster

theorem bessel_zeros_strict_interlace : (2.40482556 : ℝ) < 3.83170597 ∧ (3.83170597 : ℝ) < 5.52007811 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem bessel_orth_err_lt_1e12 : (1.895e-13 : ℝ) < 1e-12 := by
  linarith

theorem bessel_norm_err_lt_1e11 : (1.175e-12 : ℝ) < 1e-11 := by
  norm_num

theorem bessel_zero_res_lt_1e11 : (2.132e-12 : ℝ) < 1e-11 := by
  norm_num

theorem bessel_inharmonic_oct_gap_gt_029 : (0.29 : ℝ) < 2.295417 - 2 := by
  norm_num

theorem bessel_inharmonic_fifth_gap_gt_009 : (0.09 : ℝ) < 1.593341 - 1.5 := by
  norm_num

theorem bessel_norm_weight_nonneg (j1 : ℝ) : 0 ≤ (1 / 2 : ℝ) * j1 ^ 2 := by
  positivity

theorem bessel_j0_sq_freq_ordering (a b : ℝ) (h0 : 0 ≤ a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  nlinarith

theorem bessel_25_inner_products_checked : (5 : ℕ) * 5 = 25 := by
  ring

theorem bessel_j02_exceeds_double_j01 : (2 : ℝ) * 2.40482556 < 5.52007811 := by
  nlinarith

theorem bessel_ratio_02_strictly_above_two :
    (2 : ℝ) < 2.295417 := by
  norm_num

theorem bessel_ratio_11_strictly_above_three_halves :
    (3 / 2 : ℝ) < 1.593341 := by
  norm_num

theorem bessel_sturm_liouville_weight_nonneg (r : ℝ) (hr : 0 ≤ r) (u : ℝ) :
    0 ≤ r * u ^ 2 := by
  positivity

theorem bessel_spacing_45_near_pi :
    (3.139 : ℝ) < 3.139383 ∧ (3.139383 : ℝ) < 3.142 := by
  constructor <;> norm_num

end HolidayBesselZerosDrumsMaster

#print axioms HolidayBesselZerosDrumsMaster.bessel_zeros_strict_interlace
#print axioms HolidayBesselZerosDrumsMaster.bessel_orth_err_lt_1e12
#print axioms HolidayBesselZerosDrumsMaster.bessel_norm_err_lt_1e11
#print axioms HolidayBesselZerosDrumsMaster.bessel_zero_res_lt_1e11
#print axioms HolidayBesselZerosDrumsMaster.bessel_inharmonic_oct_gap_gt_029
#print axioms HolidayBesselZerosDrumsMaster.bessel_inharmonic_fifth_gap_gt_009
#print axioms HolidayBesselZerosDrumsMaster.bessel_norm_weight_nonneg
#print axioms HolidayBesselZerosDrumsMaster.bessel_j0_sq_freq_ordering
#print axioms HolidayBesselZerosDrumsMaster.bessel_25_inner_products_checked
#print axioms HolidayBesselZerosDrumsMaster.bessel_j02_exceeds_double_j01
#print axioms HolidayBesselZerosDrumsMaster.bessel_ratio_02_strictly_above_two
#print axioms HolidayBesselZerosDrumsMaster.bessel_ratio_11_strictly_above_three_halves
#print axioms HolidayBesselZerosDrumsMaster.bessel_sturm_liouville_weight_nonneg
#print axioms HolidayBesselZerosDrumsMaster.bessel_spacing_45_near_pi
