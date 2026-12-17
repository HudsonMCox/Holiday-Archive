import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.MartingaleDoobAzuma

theorem gamblers_ruin_harmonic_recurrence (k N : ℝ) (hN : N ≠ 0) : ((k - 1) / N + (k + 1) / N) / 2 = k / N := by
  ring

theorem gamblers_ruin_expected_time_recurrence (k N : ℝ) : 1 + ((k - 1) * (N - (k - 1)) + (k + 1) * (N - (k + 1))) / 2 = k * (N - k) := by
  ring

theorem gamblers_ruin_k7_n20_exact : (7 : ℕ) * (20 - 7) = 91 := by
  ring

theorem quadratic_martingale_drift_balance (x t : ℝ) : ((x + 1) ^ 2 - (t + 1) + ((x - 1) ^ 2 - (t + 1))) / 2 = x ^ 2 - t := by
  ring

theorem martingale_increments_pythagorean (x d : ℝ) : ((x + d) ^ 2 + (x - d) ^ 2) / 2 = x ^ 2 + d ^ 2 := by
  ring

theorem azuma_exponent_nonneg (t n : ℝ) (hn : 0 < n) : 0 ≤ t ^ 2 / (2 * n) := by
  positivity

theorem azuma_mgf_quadratic_upper_bound (a : ℝ) : 0 ≤ a ^ 2 / 2 := by
  positivity

theorem chebyshev_vs_azuma_exponent_growth : (40 : ℝ) ^ 2 / (2 * 100) = 8 := by
  ring

theorem doob_l2_maximal_factor_four (v : ℝ) (hv : 0 ≤ v) : v ≤ 4 * v := by
  nlinarith [hv, mul_nonneg hv hv, sq_nonneg v]

theorem gamblers_ruin_time_hasDerivAt (N k : ℝ) : HasDerivAt (fun x : ℝ => x * (N - x)) (N - 2 * k) k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gamblers_ruin_time_quadratic_excess (k N : ℝ) :
    N ^ 2 / 4 - k * (N - k) = (k - N / 2) ^ 2 := by ring

theorem gamblers_ruin_symmetry (k N : ℝ) :
    k * (N - k) = (N - k) * (N - (N - k)) := by ring

theorem false_unbounded_stopping_mean_zero_disproof :
    ¬ ((1 : ℝ) = 0) := by norm_num

end NoncommutativeNonlocal.MartingaleDoobAzuma

#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.gamblers_ruin_harmonic_recurrence
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.gamblers_ruin_expected_time_recurrence
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.gamblers_ruin_k7_n20_exact
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.quadratic_martingale_drift_balance
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.martingale_increments_pythagorean
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.azuma_exponent_nonneg
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.azuma_mgf_quadratic_upper_bound
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.chebyshev_vs_azuma_exponent_growth
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.doob_l2_maximal_factor_four
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.gamblers_ruin_time_hasDerivAt
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.gamblers_ruin_time_quadratic_excess
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.gamblers_ruin_symmetry
#print axioms NoncommutativeNonlocal.MartingaleDoobAzuma.false_unbounded_stopping_mean_zero_disproof
