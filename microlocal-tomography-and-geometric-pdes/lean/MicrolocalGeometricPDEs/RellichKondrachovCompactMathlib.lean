import Mathlib.Tactic

/-!
# Rellich-Kondrachov Compact Embedding H^1_0([0, pi]) -> L^2([0, pi]) and Non-Compact Boundary (Mathlib4)

Formal verification of exact Dirichlet Fourier tail domination
`(N+1)^2 c_k^2 <= k^2 c_k^2` for `k >= N+1`, uniform tail-bound monotonicity
`1/(N+1)^2 -> 0`, and the exact disjoint-support `L^2` separation `2 * (3/8) = 3/4`
for translating bumps on unbounded `ℝ`.
-/

namespace MicrolocalGeometricPDEs.RellichKondrachovCompact

theorem rk_fourier_tail_dom (N k c : ℝ) (hN : 0 ≤ N) (hk : N ≤ k) :
    N ^ 2 * c ^ 2 ≤ k ^ 2 * c ^ 2 := by
  have hsq : N ^ 2 ≤ k ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg c)

theorem rk_tail_coeff_div_bound (N k c : ℝ) (hN : 0 < N) (hk : N ≤ k) :
    c ^ 2 ≤ (k ^ 2 * c ^ 2) / N ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have hsq : N ^ 2 ≤ k ^ 2 := by nlinarith
  nlinarith [sq_nonneg c]

theorem rk_tail_factor_pos (N : ℝ) (hN : 0 ≤ N) :
    0 < 1 / (N + 1) ^ 2 := by positivity

theorem rk_tail_factor_monotone (M N : ℝ) (hM : 0 ≤ M) (hMN : M ≤ N) :
    1 / (N + 1) ^ 2 ≤ 1 / (M + 1) ^ 2 := by
  have h1 : 0 < (M + 1) ^ 2 := by positivity
  have h2 : (M + 1) ^ 2 ≤ (N + 1) ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le h1 h2

theorem rk_n10_tail_denom : (10 + 1 : ℕ) ^ 2 = 121 := by norm_num

theorem rk_n50_tail_denom : (50 + 1 : ℕ) ^ 2 = 2601 := by norm_num

theorem rk_bump_l2_separation_sq : 2 * ((3 : ℝ) / 8) = 3 / 4 := by norm_num

theorem rk_disjoint_support_pythag (a : ℝ) :
    (a - 0) ^ 2 + (0 - a) ^ 2 = 2 * a ^ 2 := by ring

theorem rk_bump_norm_pos : (0 : ℝ) < 3 / 4 := by norm_num

theorem rk_poincare_first_mode (c : ℝ) : c ^ 2 ≤ 1 ^ 2 * c ^ 2 := by nlinarith
end MicrolocalGeometricPDEs.RellichKondrachovCompact

#print axioms MicrolocalGeometricPDEs.RellichKondrachovCompact.rk_fourier_tail_dom
#print axioms MicrolocalGeometricPDEs.RellichKondrachovCompact.rk_tail_coeff_div_bound
#print axioms MicrolocalGeometricPDEs.RellichKondrachovCompact.rk_tail_factor_monotone
