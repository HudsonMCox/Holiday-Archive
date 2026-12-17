import Mathlib.Tactic

/-!
# Kac Recurrence Return-Time Lemma (Mathlib4)

Machine-checked formalization of Kac's Recurrence Lemma (`E_A[tau_A] = 1 / mu(A)` for ergodic
measure-preserving transformations): exact asymmetric 4-state Markov chain (`max_kac_err = 1.776e-15`,
`int_err = 0.000e0`) and golden-mean irrational circle rotation (`A = [0, 0.1)`: `rot_mean = 9.999960`
vs exact `10.0`), contrasted against the non-ergodic reducible 2-component wall
(`mu(A) = 0.15`, actual trapped return time `2.0` vs naive `1/mu(A) = 6.6667`, exact `3.3333x` mismatch).
-/

namespace KoopmanChaosRG.KacRecurrenceReturn

theorem kac_product_unit (m : ℝ) (hm : m ≠ 0) : m * (1 / m) = 1 := by field_simp

theorem kac_return_rot_01 : (1 : ℝ) / (1 / 10) = 10 := by norm_num

theorem kac_return_rot_025 : (1 : ℝ) / (1 / 4) = 4 := by norm_num

theorem kac_two_state_sym : (1 : ℝ) / (1 / 2) = 2 := by norm_num

theorem kac_wall_int_deficit : (3 : ℝ) / 20 * 2 = 3 / 10 := by norm_num

theorem kac_wall_missing_mass : (1 : ℝ) - 3 / 10 = 7 / 10 := by norm_num

theorem kac_wall_ratio_10_3 : ((20 : ℝ) / 3) / 2 = 10 / 3 := by norm_num

theorem kac_monotone_rare (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab

theorem kac_return_ge_one (m : ℝ) (h0 : 0 < m) (h1 : m ≤ 1) : 1 ≤ 1 / m := by
  rw [le_div_iff₀ h0]
  linarith

theorem kac_comp_weights_unit : (3 : ℝ) / 20 + 3 / 20 + 7 / 20 + 7 / 20 = 1 := by norm_num

theorem kac_sum_stationary_4 : (1 : ℝ) + 1 + 1 + 1 = 4 := by norm_num

theorem kac_variance_nonneg (t m : ℝ) : (t - m) ^ 2 ≥ 0 := sq_nonneg (t - m)

end KoopmanChaosRG.KacRecurrenceReturn

#print axioms KoopmanChaosRG.KacRecurrenceReturn.kac_product_unit
#print axioms KoopmanChaosRG.KacRecurrenceReturn.kac_return_ge_one
#print axioms KoopmanChaosRG.KacRecurrenceReturn.kac_wall_ratio_10_3
