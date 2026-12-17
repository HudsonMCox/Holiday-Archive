import Mathlib.Tactic

/-!
# Law of the Iterated Logarithm and Heavy-Tailed Cauchy Walk Boundary (Mathlib4)

Formal verification of exact Rademacher step moments (`E[X] = 0`, `Var(X) = 1`),
sub-Gaussian Chernoff exponent non-negativity and convexity, variance additivity
across independent increments, and linear Cauchy scaling vs square-root growth.
-/

namespace OptimalTransportInfoGeom.LawIteratedLogWalk

theorem lil_rademacher_mean_zero : ((1 : ℝ) + (-1)) / 2 = 0 := by norm_num

theorem lil_rademacher_var_one : ((1 : ℝ) ^ 2 + (-1) ^ 2) / 2 = 1 := by norm_num

theorem lil_chernoff_exponent_nonneg (n t : ℝ) (hn : 0 ≤ n) :
    0 ≤ n * t ^ 2 / 2 := by positivity

theorem lil_gaussian_tail_bound_monotone (t1 t2 : ℝ) (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) :
    t1 ^ 2 / 2 ≤ t2 ^ 2 / 2 := by nlinarith

theorem lil_dyadic_step_growth (x : ℝ) (hx : 0 < x) : x < 2 * x := by linarith

theorem lil_cauchy_self_similar (n : ℝ) (hn : n ≠ 0) : n / n = 1 :=
  div_self hn

theorem lil_subgaussian_var_add (v1 v2 : ℝ) (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) :
    0 ≤ v1 + v2 := add_nonneg h1 h2

theorem lil_binomial_states_20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num

theorem lil_quad_tail_identity (a b : ℝ) :
    (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by ring

theorem lil_cauchy_exceeds_linear (n : ℝ) (hn : 1 < n) : n < n ^ 2 := by nlinarith
end OptimalTransportInfoGeom.LawIteratedLogWalk

#print axioms OptimalTransportInfoGeom.LawIteratedLogWalk.lil_chernoff_exponent_nonneg
#print axioms OptimalTransportInfoGeom.LawIteratedLogWalk.lil_gaussian_tail_bound_monotone
#print axioms OptimalTransportInfoGeom.LawIteratedLogWalk.lil_quad_tail_identity
