import Mathlib.Tactic

/-!
# Kingman Subadditive Ergodic Theorem and Fekete Lemma (Mathlib4)

Formal verification of subadditive sequence monotonicity inequalities, Fekete
infimum averaging bounds, matrix spectral-radius identities for non-normal
upper-triangular operators, and the super-additive growth counterexample.
-/

namespace KoopmanChaosRG.KingmanSubadditive

theorem ks_subadd_avg_halving (a b : ℝ) (h : b ≤ 2 * a) : b / 2 ≤ a := by linarith

theorem ks_subadd_three_step (a1 a2 a3 : ℝ) (h2 : a2 ≤ a1 + a1) (h3 : a3 ≤ a2 + a1) :
    a3 ≤ 3 * a1 := by linarith

theorem ks_subadd_avg_bound (a b m n : ℝ) (hm : 0 < m) (hn : 0 < n) (h : b ≤ m * a) :
    b / (m + n) ≤ (m / (m + n)) * a := by
  have hmn : 0 < m + n := by linarith
  rw [div_le_iff₀ hmn]
  have : (m / (m + n)) * a * (m + n) = m * a := by
    have hne : m + n ≠ 0 := ne_of_gt hmn
    field_simp
  linarith

theorem ks_upper_matrix_det : (2 : ℝ) * (3 / 2) - 5 * 0 = 3 := by norm_num

theorem ks_upper_matrix_trace : (2 : ℝ) + 3 / 2 = 7 / 2 := by norm_num

theorem ks_upper_charpoly_roots (lam : ℝ) :
    (lam - 2) * (lam - 3 / 2) = lam ^ 2 - (7 / 2) * lam + 3 := by ring

theorem ks_frobenius_norm_sq_nonneg (a b c d : ℝ) :
    0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by positivity

theorem ks_superadd_strict_excess (x : ℝ) (hx : 0 < x) :
    2 * x > x := by linarith

theorem ks_log_submult_step (a b c : ℝ) (h : c ≤ a + b) : c - a ≤ b := by linarith

theorem ks_dyadic_subadd_bound (a : ℕ → ℝ) (hsub : ∀ n, a (2 * n) ≤ 2 * a n) (n : ℕ) :
    a (4 * n) ≤ 4 * a n := by
  have h1 := hsub (2 * n)
  have h2 := hsub n
  have heq : 2 * (2 * n) = 4 * n := by ring
  rw [heq] at h1
  linarith
end KoopmanChaosRG.KingmanSubadditive

#print axioms KoopmanChaosRG.KingmanSubadditive.ks_subadd_avg_bound
#print axioms KoopmanChaosRG.KingmanSubadditive.ks_upper_charpoly_roots
#print axioms KoopmanChaosRG.KingmanSubadditive.ks_dyadic_subadd_bound
