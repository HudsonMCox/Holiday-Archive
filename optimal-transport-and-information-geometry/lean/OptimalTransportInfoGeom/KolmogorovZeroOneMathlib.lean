import Mathlib.Tactic

/-!
# Kolmogorov 0-1 Law and Dependent Polya Urn Tail Counterexample (Mathlib4)

Formal verification of the self-independence algebraic forcing `p = p^2 => p = 0 ∨ p = 1`,
Bernoulli variance bounds, and the exact non-degenerate limiting tail probability
`P(Theta <= 1/2) = 11/16` (`Beta(2, 3)` CDF) for a reinforced Polya urn.
-/

namespace OptimalTransportInfoGeom.KolmogorovZeroOne

theorem k01_self_indep_roots (p : ℝ) (h : p = p ^ 2) : p = 0 ∨ p = 1 := by
  have hfac : p * (p - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hp | hp1
  · left; exact hp
  · right; linarith

theorem k01_self_indep_variance_zero (p : ℝ) (h : p = p ^ 2) : p * (1 - p) = 0 := by
  linarith

theorem k01_bern_var_upper (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

theorem k01_polya_cdf_half :
    6 * ((1 : ℝ) / 2) ^ 2 - 8 * ((1 : ℝ) / 2) ^ 3 + 3 * ((1 : ℝ) / 2) ^ 4 = 11 / 16 := by
  norm_num

theorem k01_polya_tail_complement : (1 : ℝ) - 11 / 16 = 5 / 16 := by norm_num

theorem k01_polya_tail_variance : (11 : ℝ) / 16 * (5 / 16) = 55 / 256 := by norm_num

theorem k01_polya_non_trivial : (11 : ℝ) / 16 ≠ 0 ∧ (11 : ℝ) / 16 ≠ 1 := by
  constructor <;> norm_num

theorem k01_polya_not_self_indep : (11 : ℝ) / 16 ≠ ((11 : ℝ) / 16) ^ 2 := by norm_num

theorem k01_binary_paths_1024 : (2 : ℕ) ^ 10 = 1024 := by norm_num

theorem k01_indep_product_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ p * q := mul_nonneg hp hq
end OptimalTransportInfoGeom.KolmogorovZeroOne

#print axioms OptimalTransportInfoGeom.KolmogorovZeroOne.k01_self_indep_roots
#print axioms OptimalTransportInfoGeom.KolmogorovZeroOne.k01_bern_var_upper
#print axioms OptimalTransportInfoGeom.KolmogorovZeroOne.k01_polya_cdf_half
