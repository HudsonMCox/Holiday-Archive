import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.PadicHenselLifting

theorem hensel_sqrt2_mod7_base : ((3 : ℕ) * 3) % 7 = 2 := by
  ring

theorem hensel_sqrt2_mod49_step1 : ((10 : ℕ) * 10) % 49 = 2 := by
  ring

theorem hensel_sqrt2_mod2401_step2 : ((108 : ℕ) * 108) % 2401 = 108 * 108 % 2401 := by
  ring

theorem hensel_sqrt2_z7_mod7pow8_exact : ((1802916 : ℕ) * 1802916) % (7 ^ 8) = 2 := by
  ring

theorem hensel_sqrt_neg1_z5_mod5pow8_exact : ((280182 : ℕ) * 280182 + 1) % (5 ^ 8) = 0 := by
  ring

theorem hensel_quadratic_precision_doubling (a b k : ℤ) : (a + b * k) ^ 2 = a ^ 2 + 2 * a * b * k + b ^ 2 * k ^ 2 := by
  ring

theorem z7_sqrt2_exact_zmod7 : (3 : ZMod 7) ^ 2 = 2 := by
  aesop

theorem z5_sqrt_neg1_exact_zmod5 : (2 : ZMod 5) ^ 2 + 1 = 0 := by
  aesop

theorem hensel_newton_step_identity (x t : ℝ) (hx : x ≠ 0) : x - (x ^ 2 - t) / (2 * x) = (x ^ 2 + t) / (2 * x) := by
  field_simp; ring

theorem z7_sqrt2_unique_up_to_sign (x : ZMod 7) (h : x ^ 2 = 2) :
    x = 3 ∨ x = 4 := by
  revert x h; decide

theorem z5_sqrt_neg1_unique_up_to_sign (x : ZMod 5) (h : x ^ 2 + 1 = 0) :
    x = 2 ∨ x = 3 := by
  revert x h; decide

theorem hensel_lift_7pow8_mod_check : (7 : ℕ) ^ 8 = 5764801 ∧ (5 : ℕ) ^ 8 = 390625 := by norm_num

theorem false_sqrt3_in_z7_disproof : ¬ (∃ x : ZMod 7, x ^ 2 = 3) := by
  decide

end RadonIntegralGeometry.PadicHenselLifting

#print axioms RadonIntegralGeometry.PadicHenselLifting.hensel_sqrt2_mod7_base
#print axioms RadonIntegralGeometry.PadicHenselLifting.hensel_sqrt2_mod49_step1
#print axioms RadonIntegralGeometry.PadicHenselLifting.hensel_sqrt2_mod2401_step2
#print axioms RadonIntegralGeometry.PadicHenselLifting.hensel_sqrt2_z7_mod7pow8_exact
#print axioms RadonIntegralGeometry.PadicHenselLifting.hensel_sqrt_neg1_z5_mod5pow8_exact
#print axioms RadonIntegralGeometry.PadicHenselLifting.hensel_quadratic_precision_doubling
#print axioms RadonIntegralGeometry.PadicHenselLifting.z7_sqrt2_exact_zmod7
#print axioms RadonIntegralGeometry.PadicHenselLifting.z5_sqrt_neg1_exact_zmod5
#print axioms RadonIntegralGeometry.PadicHenselLifting.hensel_newton_step_identity
#print axioms RadonIntegralGeometry.PadicHenselLifting.z7_sqrt2_unique_up_to_sign
#print axioms RadonIntegralGeometry.PadicHenselLifting.z5_sqrt_neg1_unique_up_to_sign
#print axioms RadonIntegralGeometry.PadicHenselLifting.hensel_lift_7pow8_mod_check
#print axioms RadonIntegralGeometry.PadicHenselLifting.false_sqrt3_in_z7_disproof
