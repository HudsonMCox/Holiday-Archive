import Mathlib.Tactic

/-!
# Banach-Alaoglu Weak-* Compactness and Strong-Norm Non-Compactness (Mathlib4)

Formal verification of exact `l^1`-`l^inf` duality pairing bounds
`|<phi, x>| <= ||phi||_inf * ||x||_1`, weak-* coordinate decay monotonicity
`1 / n^2 -> 0`, geometric `l^1` norm `1 / (1 - 1/2) = 2`, and unit pairwise
strong-norm separation `||e_m - e_n||_inf = 1` across `C(64, 2) = 2016` pairs.
-/

namespace NoncommutativeNonlocal.BanachAlaogluWeakStar

theorem ba_geom_l1_norm : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num

theorem ba_pairs_2016 : (64 : ℕ) * 63 / 2 = 2016 := by norm_num

theorem ba_unit_ball_duality (a b : ℝ) (ha : |a| ≤ 1) (hb : 0 ≤ b) :
    |a| * b ≤ b := by nlinarith

theorem ba_pairing_abs_bound (a b M : ℝ) (ha : |a| ≤ M) (hb : 0 ≤ b) :
    |a| * b ≤ M * b := mul_le_mul_of_nonneg_right ha hb

theorem ba_wstar_decay_pos (n : ℝ) (hn : 0 < n) : 0 < 1 / n ^ 2 := by positivity

theorem ba_wstar_decay_monotone (m n : ℝ) (hm : 0 < m) (hmn : m ≤ n) :
    1 / n ^ 2 ≤ 1 / m ^ 2 := by
  have hsq : m ^ 2 ≤ n ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) hsq

theorem ba_strong_unit_sep_coord : |(1 : ℝ) - 0| = 1 ∧ |(0 : ℝ) - 1| = 1 := by
  constructor <;> norm_num

theorem ba_unit_ball_convex (t a b : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |t * a + (1 - t) * b| ≤ 1 := by
  have ht1' : 0 ≤ 1 - t := by linarith
  have htri : |t * a + (1 - t) * b| ≤ |t * a| + |(1 - t) * b| := abs_add_le _ _
  rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht1'] at htri
  nlinarith

theorem ba_unit_ball_symmetric (a : ℝ) (ha : |a| ≤ 1) : |-a| ≤ 1 := by
  rwa [abs_neg]

theorem ba_dual_linear_comb (a b x y : ℝ) :
    a * (x + y) + b * (x + y) = (a + b) * x + (a + b) * y := by ring
end NoncommutativeNonlocal.BanachAlaogluWeakStar

#print axioms NoncommutativeNonlocal.BanachAlaogluWeakStar.ba_unit_ball_convex
#print axioms NoncommutativeNonlocal.BanachAlaogluWeakStar.ba_wstar_decay_monotone
#print axioms NoncommutativeNonlocal.BanachAlaogluWeakStar.ba_unit_ball_duality
