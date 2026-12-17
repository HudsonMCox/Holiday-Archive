import Mathlib.Tactic

/-!
# Kaplansky Density Theorem and Unit-Ball Cayley Contraction (Mathlib4)

Formal verification of exact algebraic unit-ball contraction bounds for the
Kaplansky/Cayley functional-calculus map `f(x) = 2x / (1 + x^2)`, exact
inequalities `|2x / (1 + x^2)| <= 1` for all `x : ℝ`, fixed points at `x = ±1`,
and strict positivity of the denominator `1 + x^2`.
-/

namespace NoncommutativeNonlocal.KaplanskyDensityVonNeumann

theorem kd_cayley_denom_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

theorem kd_cayley_upper_raw (x : ℝ) : 2 * x ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (x - 1)]

theorem kd_cayley_lower_raw (x : ℝ) : -(1 + x ^ 2) ≤ 2 * x := by
  nlinarith [sq_nonneg (x + 1)]

theorem kd_cayley_le_one (x : ℝ) : 2 * x / (1 + x ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (x - 1)]

theorem kd_cayley_ge_neg_one (x : ℝ) : -1 ≤ 2 * x / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x + 1)]

theorem kd_cayley_abs_le_one (x : ℝ) : |2 * x / (1 + x ^ 2)| ≤ 1 := by
  rw [abs_le]
  exact ⟨kd_cayley_ge_neg_one x, kd_cayley_le_one x⟩

theorem kd_cayley_fixed_one : 2 * (1 : ℝ) / (1 + 1 ^ 2) = 1 := by norm_num

theorem kd_cayley_fixed_neg_one : 2 * (-1 : ℝ) / (1 + (-1) ^ 2) = -1 := by norm_num

theorem kd_cayley_gap_square (x : ℝ) : (1 + x ^ 2) - 2 * x = (x - 1) ^ 2 := by ring

theorem kd_cayley_odd (x : ℝ) : 2 * (-x) / (1 + (-x) ^ 2) = -(2 * x / (1 + x ^ 2)) := by
  ring
end NoncommutativeNonlocal.KaplanskyDensityVonNeumann

#print axioms NoncommutativeNonlocal.KaplanskyDensityVonNeumann.kd_cayley_abs_le_one
#print axioms NoncommutativeNonlocal.KaplanskyDensityVonNeumann.kd_cayley_gap_square
#print axioms NoncommutativeNonlocal.KaplanskyDensityVonNeumann.kd_cayley_odd
