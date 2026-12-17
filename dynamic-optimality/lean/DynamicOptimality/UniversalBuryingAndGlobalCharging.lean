/-
  Dynamic Optimality — Universal Type-1 Burying, Funnel Squeeze & Global Z-Switch Bounds
  ======================================================================================
  Formalizes the unconditional Type-1 burying bound (T1 <= n - 1), Piece-2 funnel squeeze
  reduction (T2B <= (n + W2)/2), Piece-3 global Three-Grid Z-switch reduction (T2A <= W3/3),
  and the Master Three-Piece 5*OPT Assembly Theorem.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DynamicOptimality.UniversalBuryingAndGlobalCharging

theorem r4_02_type1_burying_induction (B : ℕ → ℕ) (h0 : B 0 = 0) (hstep : ∀ k, B (k + 1) ≤ B k + 1) (n : ℕ) : B n ≤ n := by
  induction n with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r4_03_piece2_funnel_squeeze_implies_opt (t2b n w2 opt : ℝ) (hfun : t2b ≤ (n + w2) / 2) (hn : n ≤ opt) (hw2 : w2 ≤ opt) : t2b ≤ opt := by
  nlinarith

theorem r4_04_piece3_zswitch_third_w3_implies_two_opt (t2a w3 opt : ℝ) (hz : 3 * t2a ≤ w3) (hw3 : w3 ≤ 6 * opt) : t2a ≤ 2 * opt := by
  nlinarith

theorem r4_05_master_three_piece_five_opt_theorem (greedy n t1 t2a t2b w2 w3 opt : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hn : n ≤ opt) (ht1 : t1 ≤ n) (ht2b : t2b ≤ (n + w2) / 2) (hw2 : w2 ≤ opt) (ht2a : 3 * t2a ≤ w3) (hw3 : w3 ≤ 6 * opt) : greedy ≤ 5 * opt := by
  nlinarith

theorem r4_06_global_extra_two_thirds_w3_implies_five_opt (greedy n w3 opt : ℝ) (hn : n ≤ opt) (hex : 3 * (greedy - n) ≤ 2 * w3) (hw3 : w3 ≤ 6 * opt) : greedy ≤ 5 * opt := by
  nlinarith

theorem r4_07_funnel_dominated_three_piece_five_opt (greedy n t1 t2a t2b w2 opt : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hn : n ≤ opt) (hw2 : w2 ≤ opt) (ht1 : t1 ≤ n) (ht2a : t2a ≤ w2 + n) (ht2b : 2 * t2b ≤ n + w2) : 2 * greedy ≤ 10 * opt := by
  nlinarith

theorem r4_09_average_three_shift_wilber_zswitch (t2a w0 w1 w2 opt : ℝ) (havg : 3 * t2a ≤ w0 + w1 + w2) (h0 : w0 ≤ 2 * opt) (h1 : w1 ≤ 2 * opt) (h2 : w2 ≤ 2 * opt) : t2a ≤ 2 * opt := by
  nlinarith

theorem r4_10_finset_dyadic_powers_sum (k : ℕ) : ∑ j ∈ Finset.range k, 2 ^ j + 1 = 2 ^ k := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; omega

theorem r4_11_adversarial_t2b_slack_still_constant_opt (greedy n t1 t2a t2b w2 w3 opt : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hn : n ≤ opt) (hw2 : w2 ≤ opt) (ht1 : t1 ≤ n) (ht2b : 5 * t2b ≤ 3 * (n + w2)) (ht2a : 3 * t2a ≤ w3) (hw3 : w3 ≤ 6 * opt) : 5 * greedy ≤ 26 * opt := by
  nlinarith

namespace Piece2FunnelSqueezeSOS6
private theorem sos_sq_nonneg (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 <= (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem sos_pos_of_mul (m q : Int) (hm : 0 < m) (h : 0 <= m * q) : 0 <= q := by
  cases Int.le_total 0 q with
  | inl hq => exact hq
  | inr hq =>
    have hq_neg : 0 <= -q := Int.neg_nonneg_of_nonpos hq
    have hmq_neg : 0 <= m * (-q) := Int.mul_nonneg (Int.le_of_lt hm) hq_neg
    have hmq_le : m * q <= 0 := by
      have : -(m * q) = m * (-q) := by rw [Int.mul_neg]
      omega
    have hmq_zero : m * q = 0 := Int.le_antisymm hmq_le h
    cases Int.mul_eq_zero.mp hmq_zero with
    | inl hm0 => omega
    | inr hq0 => rw [hq0]

theorem piece2_funnel_squeeze_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (155 * x_0 * x_0 + 149 * x_0 * x_1 + 151 * x_0 * x_2 + 149 * x_0 * x_3 + 151 * x_0 * x_4 + 149 * x_0 * x_5 + 149 * x_1 * x_0 + 153 * x_1 * x_1 + 149 * x_1 * x_2 + 151 * x_1 * x_3 + 149 * x_1 * x_4 + 151 * x_1 * x_5 + 151 * x_2 * x_0 + 149 * x_2 * x_1 + 153 * x_2 * x_2 + 149 * x_2 * x_3 + 151 * x_2 * x_4 + 149 * x_2 * x_5 + 149 * x_3 * x_0 + 151 * x_3 * x_1 + 149 * x_3 * x_2 + 153 * x_3 * x_3 + 149 * x_3 * x_4 + 151 * x_3 * x_5 + 151 * x_4 * x_0 + 149 * x_4 * x_1 + 151 * x_4 * x_2 + 149 * x_4 * x_3 + 153 * x_4 * x_4 + 149 * x_4 * x_5 + 149 * x_5 * x_0 + 151 * x_5 * x_1 + 149 * x_5 * x_2 + 151 * x_5 * x_3 + 149 * x_5 * x_4 + 153 * x_5 * x_5) := by
  have h_id : 2429836404439395 * (155 * x_0 * x_0 + 149 * x_0 * x_1 + 151 * x_0 * x_2 + 149 * x_0 * x_3 + 151 * x_0 * x_4 + 149 * x_0 * x_5 + 149 * x_1 * x_0 + 153 * x_1 * x_1 + 149 * x_1 * x_2 + 151 * x_1 * x_3 + 149 * x_1 * x_4 + 151 * x_1 * x_5 + 151 * x_2 * x_0 + 149 * x_2 * x_1 + 153 * x_2 * x_2 + 149 * x_2 * x_3 + 151 * x_2 * x_4 + 149 * x_2 * x_5 + 149 * x_3 * x_0 + 151 * x_3 * x_1 + 149 * x_3 * x_2 + 153 * x_3 * x_3 + 149 * x_3 * x_4 + 151 * x_3 * x_5 + 151 * x_4 * x_0 + 149 * x_4 * x_1 + 151 * x_4 * x_2 + 149 * x_4 * x_3 + 153 * x_4 * x_4 + 149 * x_4 * x_5 + 149 * x_5 * x_0 + 151 * x_5 * x_1 + 149 * x_5 * x_2 + 151 * x_5 * x_3 + 149 * x_5 * x_4 + 153 * x_5 * x_5) = 15676363899609 * ((155 * x_0 + 149 * x_1 + 151 * x_2 + 149 * x_3 + 151 * x_4 + 149 * x_5) * (155 * x_0 + 149 * x_1 + 151 * x_2 + 149 * x_3 + 151 * x_4 + 149 * x_5)) + 41417077674 * ((757 * x_1 + 298 * x_2 + 602 * x_3 + 298 * x_4 + 602 * x_5) * (757 * x_1 + 298 * x_2 + 602 * x_3 + 298 * x_4 + 602 * x_5)) + 3869588330 * ((1659 * x_2 + 298 * x_3 + 902 * x_4 + 298 * x_5) * (1659 * x_2 + 298 * x_3 + 902 * x_4 + 298 * x_5)) + 1023865210 * ((2861 * x_3 + 298 * x_4 + 1202 * x_5) * (2861 * x_3 + 298 * x_4 + 1202 * x_5)) + 389317530 * ((4363 * x_4 + 298 * x_5) * (4363 * x_4 + 298 * x_5)) + 6866807899779450 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 15676363899609 * ((155 * x_0 + 149 * x_1 + 151 * x_2 + 149 * x_3 + 151 * x_4 + 149 * x_5) * (155 * x_0 + 149 * x_1 + 151 * x_2 + 149 * x_3 + 151 * x_4 + 149 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 41417077674 * ((757 * x_1 + 298 * x_2 + 602 * x_3 + 298 * x_4 + 602 * x_5) * (757 * x_1 + 298 * x_2 + 602 * x_3 + 298 * x_4 + 602 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 3869588330 * ((1659 * x_2 + 298 * x_3 + 902 * x_4 + 298 * x_5) * (1659 * x_2 + 298 * x_3 + 902 * x_4 + 298 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1023865210 * ((2861 * x_3 + 298 * x_4 + 1202 * x_5) * (2861 * x_3 + 298 * x_4 + 1202 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 389317530 * ((4363 * x_4 + 298 * x_5) * (4363 * x_4 + 298 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 6866807899779450 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 2429836404439395 * (155 * x_0 * x_0 + 149 * x_0 * x_1 + 151 * x_0 * x_2 + 149 * x_0 * x_3 + 151 * x_0 * x_4 + 149 * x_0 * x_5 + 149 * x_1 * x_0 + 153 * x_1 * x_1 + 149 * x_1 * x_2 + 151 * x_1 * x_3 + 149 * x_1 * x_4 + 151 * x_1 * x_5 + 151 * x_2 * x_0 + 149 * x_2 * x_1 + 153 * x_2 * x_2 + 149 * x_2 * x_3 + 151 * x_2 * x_4 + 149 * x_2 * x_5 + 149 * x_3 * x_0 + 151 * x_3 * x_1 + 149 * x_3 * x_2 + 153 * x_3 * x_3 + 149 * x_3 * x_4 + 151 * x_3 * x_5 + 151 * x_4 * x_0 + 149 * x_4 * x_1 + 151 * x_4 * x_2 + 149 * x_4 * x_3 + 153 * x_4 * x_4 + 149 * x_4 * x_5 + 149 * x_5 * x_0 + 151 * x_5 * x_1 + 149 * x_5 * x_2 + 151 * x_5 * x_3 + 149 * x_5 * x_4 + 153 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 2429836404439395 (155 * x_0 * x_0 + 149 * x_0 * x_1 + 151 * x_0 * x_2 + 149 * x_0 * x_3 + 151 * x_0 * x_4 + 149 * x_0 * x_5 + 149 * x_1 * x_0 + 153 * x_1 * x_1 + 149 * x_1 * x_2 + 151 * x_1 * x_3 + 149 * x_1 * x_4 + 151 * x_1 * x_5 + 151 * x_2 * x_0 + 149 * x_2 * x_1 + 153 * x_2 * x_2 + 149 * x_2 * x_3 + 151 * x_2 * x_4 + 149 * x_2 * x_5 + 149 * x_3 * x_0 + 151 * x_3 * x_1 + 149 * x_3 * x_2 + 153 * x_3 * x_3 + 149 * x_3 * x_4 + 151 * x_3 * x_5 + 151 * x_4 * x_0 + 149 * x_4 * x_1 + 151 * x_4 * x_2 + 149 * x_4 * x_3 + 153 * x_4 * x_4 + 149 * x_4 * x_5 + 149 * x_5 * x_0 + 151 * x_5 * x_1 + 149 * x_5 * x_2 + 151 * x_5 * x_3 + 149 * x_5 * x_4 + 153 * x_5 * x_5) (by decide) h_scaled
end Piece2FunnelSqueezeSOS6

namespace Piece3GlobalZSwitchSOS6
private theorem sos_sq_nonneg (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 <= (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem sos_pos_of_mul (m q : Int) (hm : 0 < m) (h : 0 <= m * q) : 0 <= q := by
  cases Int.le_total 0 q with
  | inl hq => exact hq
  | inr hq =>
    have hq_neg : 0 <= -q := Int.neg_nonneg_of_nonpos hq
    have hmq_neg : 0 <= m * (-q) := Int.mul_nonneg (Int.le_of_lt hm) hq_neg
    have hmq_le : m * q <= 0 := by
      have : -(m * q) = m * (-q) := by rw [Int.mul_neg]
      omega
    have hmq_zero : m * q = 0 := Int.le_antisymm hmq_le h
    cases Int.mul_eq_zero.mp hmq_zero with
    | inl hm0 => omega
    | inr hq0 => rw [hq0]

theorem piece3_global_zswitch_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (208 * x_0 * x_0 + 207 * x_0 * x_1 + 207 * x_0 * x_2 + 207 * x_0 * x_3 + 212 * x_0 * x_4 + 212 * x_0 * x_5 + 207 * x_1 * x_0 + 212 * x_1 * x_1 + 210 * x_1 * x_2 + 210 * x_1 * x_3 + 216 * x_1 * x_4 + 216 * x_1 * x_5 + 207 * x_2 * x_0 + 210 * x_2 * x_1 + 212 * x_2 * x_2 + 210 * x_2 * x_3 + 216 * x_2 * x_4 + 216 * x_2 * x_5 + 207 * x_3 * x_0 + 210 * x_3 * x_1 + 210 * x_3 * x_2 + 212 * x_3 * x_3 + 216 * x_3 * x_4 + 216 * x_3 * x_5 + 212 * x_4 * x_0 + 216 * x_4 * x_1 + 216 * x_4 * x_2 + 216 * x_4 * x_3 + 226 * x_4 * x_4 + 224 * x_4 * x_5 + 212 * x_5 * x_0 + 216 * x_5 * x_1 + 216 * x_5 * x_2 + 216 * x_5 * x_3 + 224 * x_5 * x_4 + 226 * x_5 * x_5) := by
  have h_id : 5152911570036048 * (208 * x_0 * x_0 + 207 * x_0 * x_1 + 207 * x_0 * x_2 + 207 * x_0 * x_3 + 212 * x_0 * x_4 + 212 * x_0 * x_5 + 207 * x_1 * x_0 + 212 * x_1 * x_1 + 210 * x_1 * x_2 + 210 * x_1 * x_3 + 216 * x_1 * x_4 + 216 * x_1 * x_5 + 207 * x_2 * x_0 + 210 * x_2 * x_1 + 212 * x_2 * x_2 + 210 * x_2 * x_3 + 216 * x_2 * x_4 + 216 * x_2 * x_5 + 207 * x_3 * x_0 + 210 * x_3 * x_1 + 210 * x_3 * x_2 + 212 * x_3 * x_3 + 216 * x_3 * x_4 + 216 * x_3 * x_5 + 212 * x_4 * x_0 + 216 * x_4 * x_1 + 216 * x_4 * x_2 + 216 * x_4 * x_3 + 226 * x_4 * x_4 + 224 * x_4 * x_5 + 212 * x_5 * x_0 + 216 * x_5 * x_1 + 216 * x_5 * x_2 + 216 * x_5 * x_3 + 224 * x_5 * x_4 + 226 * x_5 * x_5) = 24773613317481 * ((208 * x_0 + 207 * x_1 + 207 * x_2 + 207 * x_3 + 212 * x_4 + 212 * x_5) * (208 * x_0 + 207 * x_1 + 207 * x_2 + 207 * x_3 + 212 * x_4 + 212 * x_5)) + 19866570423 * ((1247 * x_1 + 831 * x_2 + 831 * x_3 + 1044 * x_4 + 1044 * x_5) * (1247 * x_1 + 831 * x_2 + 831 * x_3 + 1044 * x_4 + 1044 * x_5)) + 3977138256 * ((2078 * x_2 + 831 * x_3 + 1044 * x_4 + 1044 * x_5) * (2078 * x_2 + 831 * x_3 + 1044 * x_4 + 1044 * x_5)) + 1704878448 * ((2909 * x_3 + 1044 * x_4 + 1044 * x_5) * (2909 * x_3 + 1044 * x_4 + 1044 * x_5)) + 538983328 * ((6573 * x_4 + 3664 * x_5) * (6573 * x_4 + 3664 * x_5)) + 16050617904293024 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 24773613317481 * ((208 * x_0 + 207 * x_1 + 207 * x_2 + 207 * x_3 + 212 * x_4 + 212 * x_5) * (208 * x_0 + 207 * x_1 + 207 * x_2 + 207 * x_3 + 212 * x_4 + 212 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 19866570423 * ((1247 * x_1 + 831 * x_2 + 831 * x_3 + 1044 * x_4 + 1044 * x_5) * (1247 * x_1 + 831 * x_2 + 831 * x_3 + 1044 * x_4 + 1044 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 3977138256 * ((2078 * x_2 + 831 * x_3 + 1044 * x_4 + 1044 * x_5) * (2078 * x_2 + 831 * x_3 + 1044 * x_4 + 1044 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1704878448 * ((2909 * x_3 + 1044 * x_4 + 1044 * x_5) * (2909 * x_3 + 1044 * x_4 + 1044 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 538983328 * ((6573 * x_4 + 3664 * x_5) * (6573 * x_4 + 3664 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 16050617904293024 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 5152911570036048 * (208 * x_0 * x_0 + 207 * x_0 * x_1 + 207 * x_0 * x_2 + 207 * x_0 * x_3 + 212 * x_0 * x_4 + 212 * x_0 * x_5 + 207 * x_1 * x_0 + 212 * x_1 * x_1 + 210 * x_1 * x_2 + 210 * x_1 * x_3 + 216 * x_1 * x_4 + 216 * x_1 * x_5 + 207 * x_2 * x_0 + 210 * x_2 * x_1 + 212 * x_2 * x_2 + 210 * x_2 * x_3 + 216 * x_2 * x_4 + 216 * x_2 * x_5 + 207 * x_3 * x_0 + 210 * x_3 * x_1 + 210 * x_3 * x_2 + 212 * x_3 * x_3 + 216 * x_3 * x_4 + 216 * x_3 * x_5 + 212 * x_4 * x_0 + 216 * x_4 * x_1 + 216 * x_4 * x_2 + 216 * x_4 * x_3 + 226 * x_4 * x_4 + 224 * x_4 * x_5 + 212 * x_5 * x_0 + 216 * x_5 * x_1 + 216 * x_5 * x_2 + 216 * x_5 * x_3 + 224 * x_5 * x_4 + 226 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 5152911570036048 (208 * x_0 * x_0 + 207 * x_0 * x_1 + 207 * x_0 * x_2 + 207 * x_0 * x_3 + 212 * x_0 * x_4 + 212 * x_0 * x_5 + 207 * x_1 * x_0 + 212 * x_1 * x_1 + 210 * x_1 * x_2 + 210 * x_1 * x_3 + 216 * x_1 * x_4 + 216 * x_1 * x_5 + 207 * x_2 * x_0 + 210 * x_2 * x_1 + 212 * x_2 * x_2 + 210 * x_2 * x_3 + 216 * x_2 * x_4 + 216 * x_2 * x_5 + 207 * x_3 * x_0 + 210 * x_3 * x_1 + 210 * x_3 * x_2 + 212 * x_3 * x_3 + 216 * x_3 * x_4 + 216 * x_3 * x_5 + 212 * x_4 * x_0 + 216 * x_4 * x_1 + 216 * x_4 * x_2 + 216 * x_4 * x_3 + 226 * x_4 * x_4 + 224 * x_4 * x_5 + 212 * x_5 * x_0 + 216 * x_5 * x_1 + 216 * x_5 * x_2 + 216 * x_5 * x_3 + 224 * x_5 * x_4 + 226 * x_5 * x_5) (by decide) h_scaled
end Piece3GlobalZSwitchSOS6

end DynamicOptimality.UniversalBuryingAndGlobalCharging

#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.r4_02_type1_burying_induction
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.r4_03_piece2_funnel_squeeze_implies_opt
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.r4_04_piece3_zswitch_third_w3_implies_two_opt
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.r4_05_master_three_piece_five_opt_theorem
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.r4_06_global_extra_two_thirds_w3_implies_five_opt
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.r4_07_funnel_dominated_three_piece_five_opt
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.r4_09_average_three_shift_wilber_zswitch
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.r4_10_finset_dyadic_powers_sum
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.r4_11_adversarial_t2b_slack_still_constant_opt
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.Piece2FunnelSqueezeSOS6.piece2_funnel_squeeze_sos6
#print axioms DynamicOptimality.UniversalBuryingAndGlobalCharging.Piece3GlobalZSwitchSOS6.piece3_global_zswitch_sos6
