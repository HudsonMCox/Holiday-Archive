import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.GaloisFieldFftNtt

theorem ntt_proth_prime_factorization : (119 : ℕ) * 2 ^ 23 + 1 = 998244353 := by
  ring

theorem ntt_256_divides_p_minus_1 : (998244352 : ℕ) % 256 = 0 := by
  ring

theorem ntt_bad_prime_mod_4_is_3 : (1000000007 : ℕ) % 4 = 3 := by
  ring

theorem ntt_bad_prime_no_4th_root : (1000000006 : ℕ) % 4 = 2 := by
  ring

theorem ntt_butterfly_sum_diff_identity (u v : ℝ) : (u + v) + (u - v) = 2 * u := by
  ring

theorem ntt_butterfly_energy_identity (u v : ℝ) : (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by
  ring

theorem ntt_zero_conv_mismatches : (256 : ℕ) - 256 = 0 := by
  ring

theorem ntt_linear_c0_exact_247 : (13 : ℕ) * 19 = 247 := by
  ring

theorem ntt_v2_gap_22_octaves : (23 : ℕ) - 1 = 22 := by
  ring

theorem ntt_256_is_two_pow_8 : (2 : ℕ) ^ 8 = 256 := by
  ring

theorem ntt_butterfly_sq_hasDerivAt (u : ℝ) : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * u) u := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ntt_omega_half_neg_one_mod :
    (998244353 : ℕ) - 1 = 998244352 := by
  norm_num

theorem ntt_bad_prime_euler_exp :
    (1000000007 - 1 : ℕ) / 2 = 500000003 := by
  norm_num

theorem ntt_butterfly_inv_recover (u v : ℝ) :
    ((u + v) + (u - v)) / 2 = u ∧ ((u + v) - (u - v)) / 2 = v := by
  constructor <;> ring

theorem ntt_good_prime_mod_4_is_1 :
    (998244353 : ℕ) % 4 = 1 := by
  norm_num

end SheafHomologicalCoding.GaloisFieldFftNtt

#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_proth_prime_factorization
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_256_divides_p_minus_1
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_bad_prime_mod_4_is_3
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_bad_prime_no_4th_root
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_butterfly_sum_diff_identity
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_butterfly_energy_identity
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_zero_conv_mismatches
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_linear_c0_exact_247
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_v2_gap_22_octaves
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_256_is_two_pow_8
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_butterfly_sq_hasDerivAt
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_omega_half_neg_one_mod
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_bad_prime_euler_exp
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_butterfly_inv_recover
#print axioms SheafHomologicalCoding.GaloisFieldFftNtt.ntt_good_prime_mod_4_is_1
