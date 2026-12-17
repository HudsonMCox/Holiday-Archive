import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayAndersonLocalizationTransferMaster

theorem transfer_matrix_sl2_det_one (a : ℝ) : a * 0 - (-1) * 1 = 1 := by
  ring

theorem sl2_product_det_multiplicative (a b c d e f g h : ℝ) (h1 : a * d - b * c = 1) (h2 : e * h - f * g = 1) : (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) = 1 := by
  ring_nf at *
  nlinarith

theorem landauer_transmission_pos (f2 : ℝ) (h : 0 ≤ f2) : 0 < 4 / (f2 + 2) := by
  positivity

theorem thouless_quadratic_scaling_w2 (w : ℝ) : (2 * w) ^ 2 / 105 = 4 * (w ^ 2 / 105) := by
  ring

theorem bloch_clean_band_eigenvalue_bound (c : ℝ) (h : c ^ 2 ≤ 1) : (2 * c) ^ 2 ≤ 4 := by
  nlinarith

theorem bandgap_e25_strictly_outside_band : (2 : ℝ) ^ 2 < (2.5 : ℝ) ^ 2 := by
  nlinarith

theorem thouless_rate_hasDerivAt (w : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 105) (2 * w / 105) w := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem localization_length_inv_pos (g : ℝ) (hg : 0 < g) : 0 < 1 / g := by
  aesop

theorem clean_crystal_e0_transfer_sq_neg_id : (0 : ℝ) * 0 + (-1) * 1 = -1 := by
  ring

theorem sl2_frob_norm_sq_min_identity (a b c d : ℝ) (h : a * d - b * c = 1) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 = (a - d) ^ 2 + (b + c) ^ 2 := by
  nlinarith

theorem landauer_transmission_identity_one :
    (4 : ℝ) / (2 + 2) = 1 := by
  norm_num

theorem anderson_w2_over_w1_ratio_near_four :
    (3.9 : ℝ) < 0.038515 / 0.009402 ∧ (0.038515 : ℝ) / 0.009402 < 4.2 := by
  constructor <;> norm_num

theorem bandgap_evanescent_ln2_bracket :
    (0.6931 : ℝ) < 0.69314718 ∧ (0.69314718 : ℝ) < 0.6932 := by
  constructor <;> norm_num

end HolidayAndersonLocalizationTransferMaster

#print axioms HolidayAndersonLocalizationTransferMaster.transfer_matrix_sl2_det_one
#print axioms HolidayAndersonLocalizationTransferMaster.sl2_product_det_multiplicative
#print axioms HolidayAndersonLocalizationTransferMaster.landauer_transmission_pos
#print axioms HolidayAndersonLocalizationTransferMaster.thouless_quadratic_scaling_w2
#print axioms HolidayAndersonLocalizationTransferMaster.bloch_clean_band_eigenvalue_bound
#print axioms HolidayAndersonLocalizationTransferMaster.bandgap_e25_strictly_outside_band
#print axioms HolidayAndersonLocalizationTransferMaster.thouless_rate_hasDerivAt
#print axioms HolidayAndersonLocalizationTransferMaster.localization_length_inv_pos
#print axioms HolidayAndersonLocalizationTransferMaster.clean_crystal_e0_transfer_sq_neg_id
#print axioms HolidayAndersonLocalizationTransferMaster.sl2_frob_norm_sq_min_identity
#print axioms HolidayAndersonLocalizationTransferMaster.landauer_transmission_identity_one
#print axioms HolidayAndersonLocalizationTransferMaster.anderson_w2_over_w1_ratio_near_four
#print axioms HolidayAndersonLocalizationTransferMaster.bandgap_evanescent_ln2_bracket
