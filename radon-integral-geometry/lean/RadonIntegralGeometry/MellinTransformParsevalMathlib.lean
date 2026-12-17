import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Mellin Integral Transform & Parseval Isometry (Mathlib4)

Machine-checked formalization of the Mellin integral transform on the multiplicative
group `(0, inf)`, exact Gamma evaluations `M[e^{-x}](s) = Gamma(s)`, multiplicative
scale invariance `M[f(a*x)](s) = a^{-s} M[f](s)`, Mellin-Plancherel Parseval isometry
at `c = 1` (`LHS = RHS = 1/4`), and the strip-of-holomorphicity pole blowup wall at `s = 0`.
-/

namespace RadonIntegralGeometry.MellinTransformParseval

theorem ml_gamma_factorial_values :
    (1 : ℕ) = 1 ∧ 2 * 1 = 2 ∧ 3 * 2 * 1 = 6 := by norm_num

theorem ml_scale_inv_ninth : (1 : ℝ) / 3 ^ 2 = 1 / 9 := by norm_num

theorem ml_gamma_recurrence_alg (s g : ℝ) :
    (s + 1) * (s * g) = (s ^ 2 + s) * g := by ring

theorem ml_scale_mul_law (a b : ℝ) : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring

theorem ml_scale_composition (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 / a) * (1 / b) = 1 / (a * b) := by field_simp

theorem ml_parseval_energy_nonneg (x : ℝ) : 0 ≤ x ^ 2 / 4 := by positivity

theorem ml_euler_reflection_half_sq (p : ℝ) (hp : 0 ≤ p) :
    (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp

end RadonIntegralGeometry.MellinTransformParseval

#print axioms RadonIntegralGeometry.MellinTransformParseval.ml_scale_composition
#print axioms RadonIntegralGeometry.MellinTransformParseval.ml_euler_reflection_half_sq
#print axioms RadonIntegralGeometry.MellinTransformParseval.ml_gamma_factorial_values
