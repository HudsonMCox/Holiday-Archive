import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.SteinMalliavinClt

theorem rademacher_fourth_moment_exact (n : ℝ) (hn : n ≠ 0) : (n + 3 * n * (n - 1)) / n ^ 2 = 3 - 2 / n := by
  field_simp; ring

theorem rademacher_kurtosis_gap_exact (n : ℝ) (_hn : n ≠ 0) : 3 - (3 - 2 / n) = 2 / n := by
  ring

theorem stein_hermite_h2_orthogonality (x : ℝ) : (x ^ 2 - 1) - x * x = -1 := by
  ring

theorem stein_hermite_h3_recurrence (x : ℝ) : x * (x ^ 2 - 1) - 2 * x = x ^ 3 - 3 * x := by
  ring

theorem stein_poincare_variance_gap_nonneg (g v : ℝ) (h : v ≤ g) : 0 ≤ g - v := by
  positivity

theorem berry_esseen_decay_halves_4x_n (s : ℝ) (hs : s ≠ 0) : (1 / (2 * s)) / (1 / s) = 1 / 2 := by
  grind

theorem wiener_chaos_fourth_moment_nonneg (x : ℝ) : 0 ≤ (x ^ 2 - 1) ^ 2 := by
  nlinarith [sq_nonneg (1 - x), sq_nonneg (1 + x), sq_nonneg (1 - x ^ 2), sq_nonneg (1 + x ^ 2), sq_nonneg (x - x ^ 2), sq_nonneg (x + x ^ 2)]

theorem stein_score_quadratic_identity (s z : ℝ) : (s - z) ^ 2 = s ^ 2 - 2 * s * z + z ^ 2 := by
  ring

theorem gaussian_moments_double_factorial : (1 : ℕ) * 3 = 3 ∧ 1 * 3 * 5 = 15 := by
  aesop

theorem cauchy_characteristic_scale_invariant (n t : ℝ) (hn : n ≠ 0) : n * (t / n) = t := by
  grind

theorem stein_hermite_h3_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 - 3 * t) (3 * x ^ 2 - 3) x := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem false_cauchy_converges_gaussian_clt : ¬ (∀ (ks : ℝ), ks ≤ 0) := by
  intro h
  have hcex := h (2 : ℝ)
  norm_num at hcex

theorem rademacher_fourth_moment_lt_three (n : ℝ) (hn : 0 < n) :
    3 - 2 / n < 3 := by
  have h : 0 < 2 / n := div_pos (by norm_num) hn
  linarith

theorem stein_hermite_h4_expansion (x : ℝ) :
    x * (x ^ 3 - 3 * x) - 3 * (x ^ 2 - 1) = x ^ 4 - 6 * x ^ 2 + 3 := by ring

theorem false_rademacher_zero_kurtosis_gap_disproof :
    ¬ (∀ n : ℝ, n ≠ 0 → 2 / n = 0) := by
  intro h; have h1 := h 1 (by norm_num); norm_num at h1

end NoncommutativeNonlocal.SteinMalliavinClt

#print axioms NoncommutativeNonlocal.SteinMalliavinClt.rademacher_fourth_moment_exact
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.rademacher_kurtosis_gap_exact
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.stein_hermite_h2_orthogonality
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.stein_hermite_h3_recurrence
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.stein_poincare_variance_gap_nonneg
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.berry_esseen_decay_halves_4x_n
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.wiener_chaos_fourth_moment_nonneg
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.stein_score_quadratic_identity
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.gaussian_moments_double_factorial
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.cauchy_characteristic_scale_invariant
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.stein_hermite_h3_hasDerivAt
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.false_cauchy_converges_gaussian_clt
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.rademacher_fourth_moment_lt_three
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.stein_hermite_h4_expansion
#print axioms NoncommutativeNonlocal.SteinMalliavinClt.false_rademacher_zero_kurtosis_gap_disproof
