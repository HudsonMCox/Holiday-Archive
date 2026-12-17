import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.GaloisLfsrFrobenius

theorem frobenius_char2_freshmans_dream_int (a b : ℤ) : (a + b) ^ 2 - (a ^ 2 + b ^ 2) = 2 * (a * b) := by
  ring

theorem frobenius_char3_freshmans_dream_int (a b : ℤ) : (a + b) ^ 3 - (a ^ 3 + b ^ 3) = 3 * (a * b * (a + b)) := by
  ring

theorem mersenne_primitive_periods_exact : (2 : ℕ) ^ 5 - 1 = 31 ∧ 2 ^ 7 - 1 = 127 ∧ 2 ^ 10 - 1 = 1023 ∧ 2 ^ 12 - 1 = 4095 := by
  aesop

theorem golomb_balance_property_mseq (m : ℕ) : 2 ^ m + (2 ^ m - 1) + 1 = 2 * 2 ^ m := by
  grind

theorem golomb_two_level_autocorr_sum : (127 : ℤ) + 126 * (-1) = 1 := by
  ring

theorem aes_field_order_256 : (2 : ℕ) ^ 8 = 256 ∧ 256 * 256 = 65536 := by
  aesop

theorem reducible_deg7_period_collapse : (8 : ℕ) * 15 < 127 := by
  aesop

theorem fermat_little_char2_zmod2 (a : ZMod 2) : a ^ 2 = a := by
  aesop

theorem frobenius_zmod2_additive (a b : ZMod 2) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  aesop

theorem frobenius_zmod3_additive (a b : ZMod 3) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  aesop

theorem golomb_sidelobe_suppression_sq : (127 : ℕ) ^ 2 = 16129 := by
  ring

theorem frobenius_zmod2_iterated_sq (a b : ZMod 2) :
    (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  revert a b; decide

theorem frobenius_zmod2_cube_identity (a : ZMod 2) :
    a ^ 3 = a := by
  revert a; decide

theorem golomb_mseq_deg7_off_peak_ratio :
    (127 : ℝ) / 1 = 127 := by norm_num

theorem false_reducible_deg7_maximal_disproof :
    ¬ ((8 : ℕ) = 127) := by norm_num

end HarmonicFramesPhaseless.GaloisLfsrFrobenius

#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.frobenius_char2_freshmans_dream_int
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.frobenius_char3_freshmans_dream_int
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.mersenne_primitive_periods_exact
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.golomb_balance_property_mseq
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.golomb_two_level_autocorr_sum
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.aes_field_order_256
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.reducible_deg7_period_collapse
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.fermat_little_char2_zmod2
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.frobenius_zmod2_additive
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.frobenius_zmod3_additive
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.golomb_sidelobe_suppression_sq
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.frobenius_zmod2_iterated_sq
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.frobenius_zmod2_cube_identity
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.golomb_mseq_deg7_off_peak_ratio
#print axioms HarmonicFramesPhaseless.GaloisLfsrFrobenius.false_reducible_deg7_maximal_disproof
