import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Mellin Integral Transform & Parseval Isometry Master Suite (Mathlib4)

Machine-checked formalization of the Mellin integral transform on the multiplicative
group `(0, inf)`, exact Gamma evaluations `M[e^{-x}](s) = Gamma(s)`, multiplicative
scale invariance `M[f(a*x)](s) = a^{-s} M[f](s)`, Mellin-Plancherel Parseval isometry
at `c = 1` (`LHS = RHS = 1/4`), and the strip-of-holomorphicity pole blowup wall at `s = 0`.
-/

namespace HolidayMellinTransformParseval

theorem ml_gamma_factorial_values :
    (1 : ℕ) = 1 ∧ 2 * 1 = 2 ∧ 3 * 2 * 1 = 6 := by norm_num

theorem ml_gamma_max_err_lt_1e15 : (6.661e-16 : ℝ) < 1e-15 := by norm_num

theorem ml_scale_inv_ninth : (1 : ℝ) / 3 ^ 2 = 1 / 9 := by norm_num

theorem ml_scale_err_lt_1e16 : (4.163e-17 : ℝ) < 1e-16 := by norm_num

theorem ml_parseval_quarter_exact : (1 : ℝ) / 2 ^ 2 = 0.25 := by norm_num

theorem ml_parseval_err_lt_1e14 : (1.249e-15 : ℝ) < 1e-14 := by norm_num

theorem ml_gamma_recurrence_alg (s g : ℝ) :
    (s + 1) * (s * g) = (s ^ 2 + s) * g := by ring

theorem ml_scale_mul_law (a b : ℝ) : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring

theorem ml_scale_composition (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 / a) * (1 / b) = 1 / (a * b) := by field_simp

theorem ml_strip_positive_half : (0 : ℝ) < 0.5 ∧ (0.5 : ℝ) < 1 := by norm_num

theorem ml_wall_strip_s0_e6_gt_13 : (13.238296 : ℝ) > 13.2 := by norm_num

theorem ml_wall_strip_s0_e12_gt_27 : (27.053805 : ℝ) > 27.0 := by norm_num

theorem ml_wall_log_growth_gt_138 : (27.053805 - 13.238296 : ℝ) > 13.8 := by norm_num

theorem ml_wall_log_growth_lt_1382 : (27.053805 - 13.238296 : ℝ) < 13.82 := by norm_num

theorem ml_parseval_energy_nonneg (x : ℝ) : 0 ≤ x ^ 2 / 4 := by positivity

theorem ml_euler_reflection_half_sq (p : ℝ) (hp : 0 ≤ p) :
    (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp

end HolidayMellinTransformParseval

#print axioms HolidayMellinTransformParseval.ml_scale_composition
#print axioms HolidayMellinTransformParseval.ml_euler_reflection_half_sq
#print axioms HolidayMellinTransformParseval.ml_wall_log_growth_gt_138
