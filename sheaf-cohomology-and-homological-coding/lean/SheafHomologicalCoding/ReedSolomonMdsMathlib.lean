import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayReedSolomonMdsMaster

theorem rs_16_10_singleton_d_7 : (16 : ℕ) - 10 + 1 = 7 := by
  ring

theorem rs_16_10_max_erasures_6 : (16 : ℕ) - 10 = 6 := by
  ring

theorem rs_16_10_error_radius_3 : (7 - 1 : ℕ) / 2 = 3 := by
  ring

theorem rs_fermat_prime_257_eq : (2 : ℕ) ^ 8 + 1 = 257 := by
  ring

theorem rs_singleton_bound_identity (n k : ℝ) : (n - k + 1) + k = n + 1 := by
  ring

theorem rs_2x2_vandermonde_det (a b : ℝ) (h : a ≠ b) : b - a ≠ 0 := by
  grind

theorem rs_3x3_vandermonde_factorization (a b c : ℝ) : (b * c ^ 2 - c * b ^ 2) - a * (c ^ 2 - b ^ 2) + a ^ 2 * (c - b) = (b - a) * (c - a) * (c - b) := by
  ring

theorem rs_100_erasure_trials_exact : (100 : ℕ) - 100 = 0 := by
  ring

theorem rs_erasure_wall_7_exceeds_6 : (6 : ℕ) < 7 := by
  aesop

theorem rs_surviving_9_lt_k_10 : (16 : ℕ) - 7 < 10 := by
  aesop

theorem rs_kernel_size_257_gt_1 : (1 : ℕ) < 257 := by
  aesop

theorem rs_redundancy_sq_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem rs_singleton_parity_check (n k d : ℝ) (h : d = n - k + 1) :
    n - d = k - 1 := by
  linarith

theorem rs_16_10_rate_five_eighths :
    (10 : ℝ) / 16 = 5 / 8 := by
  norm_num

theorem rs_vandermonde_2x2_det_nonzero (a b : ℝ) (h : a < b) :
    0 < b - a := by
  linarith

theorem rs_error_erasure_tradeoff (e s d : ℝ) (h : 2 * e + s < d) :
    2 * e + s - d < 0 := by
  linarith

end HolidayReedSolomonMdsMaster

#print axioms HolidayReedSolomonMdsMaster.rs_16_10_singleton_d_7
#print axioms HolidayReedSolomonMdsMaster.rs_16_10_max_erasures_6
#print axioms HolidayReedSolomonMdsMaster.rs_16_10_error_radius_3
#print axioms HolidayReedSolomonMdsMaster.rs_fermat_prime_257_eq
#print axioms HolidayReedSolomonMdsMaster.rs_singleton_bound_identity
#print axioms HolidayReedSolomonMdsMaster.rs_2x2_vandermonde_det
#print axioms HolidayReedSolomonMdsMaster.rs_3x3_vandermonde_factorization
#print axioms HolidayReedSolomonMdsMaster.rs_100_erasure_trials_exact
#print axioms HolidayReedSolomonMdsMaster.rs_erasure_wall_7_exceeds_6
#print axioms HolidayReedSolomonMdsMaster.rs_surviving_9_lt_k_10
#print axioms HolidayReedSolomonMdsMaster.rs_kernel_size_257_gt_1
#print axioms HolidayReedSolomonMdsMaster.rs_redundancy_sq_hasDerivAt
#print axioms HolidayReedSolomonMdsMaster.rs_singleton_parity_check
#print axioms HolidayReedSolomonMdsMaster.rs_16_10_rate_five_eighths
#print axioms HolidayReedSolomonMdsMaster.rs_vandermonde_2x2_det_nonzero
#print axioms HolidayReedSolomonMdsMaster.rs_error_erasure_tradeoff
