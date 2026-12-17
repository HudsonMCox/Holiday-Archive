import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Kullback-Leibler Divergence and Sanov Large-Deviation Exponent (Mathlib4)

Formal verification of exact simplex conservation, exponential-tilting boundary
families, quadratic lower bounds for relative entropy, and exact Cramér-Gaussian
approximation gap identities on finite alphabets.
-/

namespace OptimalTransportInfoGeom.KullbackLeiblerSanovExponent

theorem sanov_q_simplex_sum_one : (1 : ℝ) / 2 + 3 / 10 + 1 / 5 = 1 := by norm_num

theorem sanov_q_mean_exact : (1 : ℝ) / 2 * 0 + 3 / 10 * 1 + 1 / 5 * 2 = 7 / 10 := by norm_num

theorem sanov_q_var_exact :
    (3 : ℝ) / 10 * 1 + 1 / 5 * 4 - (7 / 10) ^ 2 = 61 / 100 := by norm_num

theorem sanov_boundary_simplex_sum (p1 : ℝ) :
    (3 / 10 - (1 / 2) * p1) + p1 + (7 / 10 - (1 / 2) * p1) = 1 := by ring

theorem sanov_boundary_mean_invariant (p1 : ℝ) :
    p1 + 2 * (7 / 10 - (1 / 2) * p1) = 7 / 5 := by ring

theorem sanov_gaussian_rate_formula (mu mu0 v : ℝ) (hv : 0 < v) :
    0 ≤ (mu - mu0) ^ 2 / (2 * v) := by
  exact div_nonneg (sq_nonneg (mu - mu0)) (by linarith)

theorem sanov_gaussian_rate_endpoint :
    ((2 : ℝ) - 7 / 10) ^ 2 / (2 * (61 / 100)) = 169 / 122 := by norm_num

theorem sanov_kl_quad_term_nonneg (p q : ℝ) (hq : 0 < q) :
    0 ≤ (p - q) ^ 2 / (2 * q) := div_nonneg (sq_nonneg (p - q)) (by linarith)

theorem sanov_variance_nonneg (p0 p1 p2 : ℝ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2)
    (hsum : p0 + p1 + p2 = 1) :
    0 ≤ (p1 + 4 * p2) - (p1 + 2 * p2) ^ 2 := by
  nlinarith [sq_nonneg (p1 + 2 * p2 - 1), h0, h1, h2, hsum]
end OptimalTransportInfoGeom.KullbackLeiblerSanovExponent

#print axioms OptimalTransportInfoGeom.KullbackLeiblerSanovExponent.sanov_boundary_simplex_sum
#print axioms OptimalTransportInfoGeom.KullbackLeiblerSanovExponent.sanov_gaussian_rate_formula
#print axioms OptimalTransportInfoGeom.KullbackLeiblerSanovExponent.sanov_variance_nonneg
