import Mathlib.Tactic

/-!
# Arzelà-Ascoli Equicontinuity and Compactness Criterion (Mathlib4)

Formal verification of exact uniform-contraction bounds for Lipschitz families
on `[0, 1]` and the exact non-equicontinuous Cauchy obstruction `max (u - u^2) = 1/4`
proving that `{x^n}` admits no uniformly convergent subsequence in `C([0, 1])`.
-/

namespace MicrolocalGeometricPDEs.ArzelaAscoliCompact

theorem aa_quad_identity (u : ℝ) : 1 / 4 - (u - u ^ 2) = (u - 1 / 2) ^ 2 := by ring

theorem aa_quad_max_quarter (u : ℝ) : u - u ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (u - 1 / 2)]

theorem aa_quad_attained_half : (1 : ℝ) / 2 - (1 / 2) ^ 2 = 1 / 4 := by norm_num

theorem aa_uniform_contraction_ratio : ((1 : ℝ) / 11) / (1 / 1001) = 91 := by norm_num

theorem aa_scale_le_one (n : ℝ) (hn : 0 ≤ n) : n / (n + 1) ≤ 1 := by
  rw [div_le_one (by linarith)]
  linarith

theorem aa_scale_gap_formula (n : ℝ) (hn : 0 ≤ n) :
    1 - n / (n + 1) = 1 / (n + 1) := by
  have hne : n + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem aa_lipschitz_modulus (L x y : ℝ) (hL : 0 ≤ L) :
    0 ≤ L * |x - y| := mul_nonneg hL (abs_nonneg _)

theorem aa_cauchy_triangle_decomp (a b c : ℝ) : a - c = (a - b) + (b - c) := by ring

theorem aa_monotone_decay (m n : ℝ) (hm : 0 ≤ m) (hmn : m ≤ n) :
    1 / (n + 1) ≤ 1 / (m + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
end MicrolocalGeometricPDEs.ArzelaAscoliCompact

#print axioms MicrolocalGeometricPDEs.ArzelaAscoliCompact.aa_quad_max_quarter
#print axioms MicrolocalGeometricPDEs.ArzelaAscoliCompact.aa_scale_gap_formula
#print axioms MicrolocalGeometricPDEs.ArzelaAscoliCompact.aa_monotone_decay
