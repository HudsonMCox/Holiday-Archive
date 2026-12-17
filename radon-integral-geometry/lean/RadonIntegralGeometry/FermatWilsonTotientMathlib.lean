import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.FermatWilsonTotient

theorem carmichael_561_factorization_exact : (3 : ℕ) * 11 * 17 = 561 := by
  ring

theorem carmichael_561_korselt_divides : 560 % 2 = 0 ∧ 560 % 10 = 0 ∧ 560 % 16 = 0 := by
  aesop

theorem carmichael_561_totient_320 : (3 - 1 : ℕ) * (11 - 1) * (17 - 1) = 320 := by
  ring

theorem miller_rabin_catches_561_sqrt_one : (67 : ℕ) ^ 2 % 561 = 1 ∧ 67 % 561 ≠ 1 ∧ 67 % 561 ≠ 560 := by
  aesop

theorem rsa_3233_modulus_and_totient : (61 : ℕ) * 53 = 3233 ∧ (60 : ℕ) * 52 = 3120 := by
  aesop

theorem rsa_3233_ed_congruent_one : ((17 : ℕ) * 2753) % 3120 = 1 := by
  ring

theorem wilson_p7_exact_congruence : (720 : ℕ) % 7 = 6 := by
  ring

theorem wilson_composite_6_fails : (120 : ℕ) % 6 = 0 := by
  ring

theorem gauss_totient_sum_n12_exact : (1 : ℕ) + 1 + 2 + 2 + 2 + 4 = 12 := by
  ring

theorem totient_prime_power_identity (p : ℝ) : (p - 1) * p + (p - 1) + 1 = p ^ 2 := by
  ring

theorem totient_rsa_pq_expansion (p q : ℝ) : (p - 1) * (q - 1) = p * q - p - q + 1 := by
  ring

theorem carmichael_561_composite_div_3 :
    (3 : ℕ) ∣ 561 := by
  exact ⟨187, by norm_num⟩

theorem carmichael_561_euler_criterion_witness :
    (67 : ℕ) * 67 = 8 * 561 + 1 := by
  norm_num

theorem rsa_3233_ed_minus_one_multiple :
    (17 : ℕ) * 2753 - 1 = 15 * 3120 := by
  norm_num

theorem wilson_p5_exact_congruence :
    (24 : ℕ) % 5 = 4 := by
  norm_num

end RadonIntegralGeometry.FermatWilsonTotient

#print axioms RadonIntegralGeometry.FermatWilsonTotient.carmichael_561_factorization_exact
#print axioms RadonIntegralGeometry.FermatWilsonTotient.carmichael_561_korselt_divides
#print axioms RadonIntegralGeometry.FermatWilsonTotient.carmichael_561_totient_320
#print axioms RadonIntegralGeometry.FermatWilsonTotient.miller_rabin_catches_561_sqrt_one
#print axioms RadonIntegralGeometry.FermatWilsonTotient.rsa_3233_modulus_and_totient
#print axioms RadonIntegralGeometry.FermatWilsonTotient.rsa_3233_ed_congruent_one
#print axioms RadonIntegralGeometry.FermatWilsonTotient.wilson_p7_exact_congruence
#print axioms RadonIntegralGeometry.FermatWilsonTotient.wilson_composite_6_fails
#print axioms RadonIntegralGeometry.FermatWilsonTotient.gauss_totient_sum_n12_exact
#print axioms RadonIntegralGeometry.FermatWilsonTotient.totient_prime_power_identity
#print axioms RadonIntegralGeometry.FermatWilsonTotient.totient_rsa_pq_expansion
#print axioms RadonIntegralGeometry.FermatWilsonTotient.carmichael_561_composite_div_3
#print axioms RadonIntegralGeometry.FermatWilsonTotient.carmichael_561_euler_criterion_witness
#print axioms RadonIntegralGeometry.FermatWilsonTotient.rsa_3233_ed_minus_one_multiple
#print axioms RadonIntegralGeometry.FermatWilsonTotient.wilson_p5_exact_congruence
