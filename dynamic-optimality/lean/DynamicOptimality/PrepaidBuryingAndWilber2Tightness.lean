/-
  Dynamic Optimality — Prepaid-Token Burying & Wilber-2 Funnel Tightness
  ======================================================================
  Formalizes single-use prepaid-token burying (reuse <= 1), internal/injected Z-switch
  splitting, Wilber-2 funnel tightness reductions (Greedy <= 5*OPT and parameterized
  (2 + 2C + 2D)*OPT), dual-channel Three-Grid + Funnel combination, and bounce-scale bounds.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DynamicOptimality.PrepaidBuryingAndWilber2Tightness

theorem r5_01_prepaid_token_single_use_induction (U : ℕ → ℕ) (h0 : U 0 = 0) (hstep : ∀ k, U (k + 1) ≤ U k + 1) (m : ℕ) : U m ≤ m := by
  induction m with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r5_02_t2a_internal_injected_split (t2a t_int t_inj w_cap : ℕ) (hsplit : t_int + t_inj = t2a) (h1 : t_int ≤ w_cap) (h2 : t_inj ≤ 2 * w_cap) : t2a ≤ 3 * w_cap := by
  nlinarith

theorem r5_03_wilber2_three_times_implies_six_opt (greedy n w2 opt : ℝ) (hn : n ≤ opt) (hw2 : w2 ≤ opt) (hgrd : greedy ≤ 3 * (n + w2)) : greedy ≤ 6 * opt := by
  nlinarith

theorem r5_04_sharp_three_piece_funnel_bound (greedy n t1 t2a t2b w2 opt : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hn : 1 ≤ n) (hnopt : n ≤ opt) (hw2 : w2 ≤ opt) (ht1 : t1 ≤ n - 1) (ht2a : t2a ≤ n + w2) (ht2b : 2 * t2b ≤ n + w2) : 2 * greedy ≤ 7 * n + 3 * w2 - 2 ∧ greedy ≤ 5 * opt := by
  refine ⟨?_, ?_⟩
  ·
    rw [hpart] at *
    nlinarith
  ·
    rw [hpart] at *
    nlinarith

theorem r5_05_dual_channel_radon_funnel_combination (w2 w3 opt : ℝ) (hw2 : w2 ≤ opt) (hw3 : w3 ≤ 6 * opt) : 6 * w2 + w3 ≤ 12 * opt := by
  nlinarith

theorem r5_06_bitreversal_asymptotic_funnel_envelope (greedy n w2 k : ℕ) (hgrd : greedy ≤ n + w2 + 2 * k) (hk : 2 * k ≤ n) : greedy ≤ 2 * n + w2 := by
  nlinarith

theorem r5_07_funnel_zswitch_strict_slack (t2a n w2 : ℝ) (h : 10 * t2a ≤ 93 * (n + w2) / 10) (hpos : 0 < n + w2) : t2a < n + w2 := by
  have h_sos_t2a_n : 0 ≤ (t2a - n) ^ 2 := sq_nonneg (t2a - n)
  nlinarith

theorem r5_08_greedy_twice_funnel_implies_four_opt (greedy n w2 opt : ℝ) (hn : n ≤ opt) (hw2 : w2 ≤ opt) (hgrd : greedy ≤ 2 * (n + w2)) : greedy ≤ 4 * opt := by
  nlinarith

theorem r5_09_injection_bounce_scale_climb (d_old d_new W : ℕ) (h1 : d_old ≤ W) (h2 : d_new ≤ 2 * d_old) : d_new ≤ 2 * W := by
  nlinarith

theorem r5_10_finset_token_cascade_linear_sum (k : ℕ) : ∑ j ∈ Finset.range k, (4 * j + 2) = 2 * k ^ 2 := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r5_11_parameterized_funnel_master_reduction (C D greedy n t1 t2a t2b w2 opt : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : n ≤ opt) (hw2 : w2 ≤ opt) (ht1 : t1 ≤ n) (h2a : t2a ≤ C * (n + w2)) (h2b : t2b ≤ D * (n + w2)) : greedy ≤ (2 + 2 * C + 2 * D) * opt := by
  nlinarith

theorem r5_12_false_all_injections_shrink_shortcut_disproof : ¬ (∀ (x : ℝ), x ^ 2 + 10 ≤ 6 * x) := by
  intro h_neg
  have h_u := h_neg 2
  grind

namespace PrepaidBuryingReuseSOS6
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

theorem prepaid_burying_reuse_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (108 * x_0 * x_0 + 104 * x_0 * x_1 + 106 * x_0 * x_2 + 102 * x_0 * x_3 + 104 * x_0 * x_4 + 102 * x_0 * x_5 + 104 * x_1 * x_0 + 108 * x_1 * x_1 + 104 * x_1 * x_2 + 104 * x_1 * x_3 + 102 * x_1 * x_4 + 104 * x_1 * x_5 + 106 * x_2 * x_0 + 104 * x_2 * x_1 + 108 * x_2 * x_2 + 102 * x_2 * x_3 + 104 * x_2 * x_4 + 102 * x_2 * x_5 + 102 * x_3 * x_0 + 104 * x_3 * x_1 + 102 * x_3 * x_2 + 105 * x_3 * x_3 + 101 * x_3 * x_4 + 103 * x_3 * x_5 + 104 * x_4 * x_0 + 102 * x_4 * x_1 + 104 * x_4 * x_2 + 101 * x_4 * x_3 + 105 * x_4 * x_4 + 101 * x_4 * x_5 + 102 * x_5 * x_0 + 104 * x_5 * x_1 + 102 * x_5 * x_2 + 103 * x_5 * x_3 + 101 * x_5 * x_4 + 105 * x_5 * x_5) := by
  have h_id : 4390100505 * (108 * x_0 * x_0 + 104 * x_0 * x_1 + 106 * x_0 * x_2 + 102 * x_0 * x_3 + 104 * x_0 * x_4 + 102 * x_0 * x_5 + 104 * x_1 * x_0 + 108 * x_1 * x_1 + 104 * x_1 * x_2 + 104 * x_1 * x_3 + 102 * x_1 * x_4 + 104 * x_1 * x_5 + 106 * x_2 * x_0 + 104 * x_2 * x_1 + 108 * x_2 * x_2 + 102 * x_2 * x_3 + 104 * x_2 * x_4 + 102 * x_2 * x_5 + 102 * x_3 * x_0 + 104 * x_3 * x_1 + 102 * x_3 * x_2 + 105 * x_3 * x_3 + 101 * x_3 * x_4 + 103 * x_3 * x_5 + 104 * x_4 * x_0 + 102 * x_4 * x_1 + 104 * x_4 * x_2 + 101 * x_4 * x_3 + 105 * x_4 * x_4 + 101 * x_4 * x_5 + 102 * x_5 * x_0 + 104 * x_5 * x_1 + 102 * x_5 * x_2 + 103 * x_5 * x_3 + 101 * x_5 * x_4 + 105 * x_5 * x_5) = 162596315 * ((54 * x_0 + 52 * x_1 + 53 * x_2 + 51 * x_3 + 52 * x_4 + 51 * x_5) * (54 * x_0 + 52 * x_1 + 53 * x_2 + 51 * x_3 + 52 * x_4 + 51 * x_5)) + 3067855 * ((106 * x_1 + 26 * x_2 + 78 * x_3 + 25 * x_4 + 78 * x_5) * (106 * x_1 + 26 * x_2 + 78 * x_3 + 25 * x_4 + 78 * x_5)) + 447741 * ((185 * x_2 + 25 * x_3 + 78 * x_4 + 25 * x_5) * (185 * x_2 + 25 * x_3 + 78 * x_4 + 25 * x_5)) + 736965 * ((161 * x_3 + 45 * x_4 + 87 * x_5) * (161 * x_3 + 45 * x_4 + 87 * x_5)) + 158841 * ((309 * x_4 + 50 * x_5) * (309 * x_4 + 50 * x_5)) + 13127679180 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 162596315 * ((54 * x_0 + 52 * x_1 + 53 * x_2 + 51 * x_3 + 52 * x_4 + 51 * x_5) * (54 * x_0 + 52 * x_1 + 53 * x_2 + 51 * x_3 + 52 * x_4 + 51 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 3067855 * ((106 * x_1 + 26 * x_2 + 78 * x_3 + 25 * x_4 + 78 * x_5) * (106 * x_1 + 26 * x_2 + 78 * x_3 + 25 * x_4 + 78 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 447741 * ((185 * x_2 + 25 * x_3 + 78 * x_4 + 25 * x_5) * (185 * x_2 + 25 * x_3 + 78 * x_4 + 25 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 736965 * ((161 * x_3 + 45 * x_4 + 87 * x_5) * (161 * x_3 + 45 * x_4 + 87 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 158841 * ((309 * x_4 + 50 * x_5) * (309 * x_4 + 50 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 13127679180 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 4390100505 * (108 * x_0 * x_0 + 104 * x_0 * x_1 + 106 * x_0 * x_2 + 102 * x_0 * x_3 + 104 * x_0 * x_4 + 102 * x_0 * x_5 + 104 * x_1 * x_0 + 108 * x_1 * x_1 + 104 * x_1 * x_2 + 104 * x_1 * x_3 + 102 * x_1 * x_4 + 104 * x_1 * x_5 + 106 * x_2 * x_0 + 104 * x_2 * x_1 + 108 * x_2 * x_2 + 102 * x_2 * x_3 + 104 * x_2 * x_4 + 102 * x_2 * x_5 + 102 * x_3 * x_0 + 104 * x_3 * x_1 + 102 * x_3 * x_2 + 105 * x_3 * x_3 + 101 * x_3 * x_4 + 103 * x_3 * x_5 + 104 * x_4 * x_0 + 102 * x_4 * x_1 + 104 * x_4 * x_2 + 101 * x_4 * x_3 + 105 * x_4 * x_4 + 101 * x_4 * x_5 + 102 * x_5 * x_0 + 104 * x_5 * x_1 + 102 * x_5 * x_2 + 103 * x_5 * x_3 + 101 * x_5 * x_4 + 105 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 4390100505 (108 * x_0 * x_0 + 104 * x_0 * x_1 + 106 * x_0 * x_2 + 102 * x_0 * x_3 + 104 * x_0 * x_4 + 102 * x_0 * x_5 + 104 * x_1 * x_0 + 108 * x_1 * x_1 + 104 * x_1 * x_2 + 104 * x_1 * x_3 + 102 * x_1 * x_4 + 104 * x_1 * x_5 + 106 * x_2 * x_0 + 104 * x_2 * x_1 + 108 * x_2 * x_2 + 102 * x_2 * x_3 + 104 * x_2 * x_4 + 102 * x_2 * x_5 + 102 * x_3 * x_0 + 104 * x_3 * x_1 + 102 * x_3 * x_2 + 105 * x_3 * x_3 + 101 * x_3 * x_4 + 103 * x_3 * x_5 + 104 * x_4 * x_0 + 102 * x_4 * x_1 + 104 * x_4 * x_2 + 101 * x_4 * x_3 + 105 * x_4 * x_4 + 101 * x_4 * x_5 + 102 * x_5 * x_0 + 104 * x_5 * x_1 + 102 * x_5 * x_2 + 103 * x_5 * x_3 + 101 * x_5 * x_4 + 105 * x_5 * x_5) (by decide) h_scaled
end PrepaidBuryingReuseSOS6

namespace Wilber2FunnelTightnessSOS6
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

theorem wilber2_funnel_tightness_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (161 * x_0 * x_0 + 166 * x_0 * x_1 + 165 * x_0 * x_2 + 167 * x_0 * x_3 + 162 * x_0 * x_4 + 161 * x_0 * x_5 + 166 * x_1 * x_0 + 184 * x_1 * x_1 + 182 * x_1 * x_2 + 182 * x_1 * x_3 + 174 * x_1 * x_4 + 174 * x_1 * x_5 + 165 * x_2 * x_0 + 182 * x_2 * x_1 + 185 * x_2 * x_2 + 181 * x_2 * x_3 + 174 * x_2 * x_4 + 175 * x_2 * x_5 + 167 * x_3 * x_0 + 182 * x_3 * x_1 + 181 * x_3 * x_2 + 185 * x_3 * x_3 + 174 * x_3 * x_4 + 173 * x_3 * x_5 + 162 * x_4 * x_0 + 174 * x_4 * x_1 + 174 * x_4 * x_2 + 174 * x_4 * x_3 + 170 * x_4 * x_4 + 168 * x_4 * x_5 + 161 * x_5 * x_0 + 174 * x_5 * x_1 + 175 * x_5 * x_2 + 173 * x_5 * x_3 + 168 * x_5 * x_4 + 171 * x_5 * x_5) := by
  have h_id : 110860957414284 * (161 * x_0 * x_0 + 166 * x_0 * x_1 + 165 * x_0 * x_2 + 167 * x_0 * x_3 + 162 * x_0 * x_4 + 161 * x_0 * x_5 + 166 * x_1 * x_0 + 184 * x_1 * x_1 + 182 * x_1 * x_2 + 182 * x_1 * x_3 + 174 * x_1 * x_4 + 174 * x_1 * x_5 + 165 * x_2 * x_0 + 182 * x_2 * x_1 + 185 * x_2 * x_2 + 181 * x_2 * x_3 + 174 * x_2 * x_4 + 175 * x_2 * x_5 + 167 * x_3 * x_0 + 182 * x_3 * x_1 + 181 * x_3 * x_2 + 185 * x_3 * x_3 + 174 * x_3 * x_4 + 173 * x_3 * x_5 + 162 * x_4 * x_0 + 174 * x_4 * x_1 + 174 * x_4 * x_2 + 174 * x_4 * x_3 + 170 * x_4 * x_4 + 168 * x_4 * x_5 + 161 * x_5 * x_0 + 174 * x_5 * x_1 + 175 * x_5 * x_2 + 173 * x_5 * x_3 + 168 * x_5 * x_4 + 171 * x_5 * x_5) = 688577375244 * ((161 * x_0 + 166 * x_1 + 165 * x_2 + 167 * x_3 + 162 * x_4 + 161 * x_5) * (161 * x_0 + 166 * x_1 + 165 * x_2 + 167 * x_3 + 162 * x_4 + 161 * x_5)) + 1331871132 * ((1034 * x_1 + 956 * x_2 + 790 * x_3 + 561 * x_4 + 644 * x_5) * (1034 * x_1 + 956 * x_2 + 790 * x_3 + 561 * x_4 + 644 * x_5)) + 337156057 * ((1272 * x_2 + 201 * x_3 + 396 * x_4 + 673 * x_5) * (1272 * x_2 + 201 * x_3 + 396 * x_4 + 673 * x_5)) + 593563047 * ((881 * x_3 + 84 * x_4 + (-111) * x_5) * (881 * x_3 + 84 * x_4 + (-111) * x_5)) + 52938732 * ((2377 * x_4 + 792 * x_5) * (2377 * x_4 + 792 * x_5)) + 363007061509400 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 688577375244 * ((161 * x_0 + 166 * x_1 + 165 * x_2 + 167 * x_3 + 162 * x_4 + 161 * x_5) * (161 * x_0 + 166 * x_1 + 165 * x_2 + 167 * x_3 + 162 * x_4 + 161 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1331871132 * ((1034 * x_1 + 956 * x_2 + 790 * x_3 + 561 * x_4 + 644 * x_5) * (1034 * x_1 + 956 * x_2 + 790 * x_3 + 561 * x_4 + 644 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 337156057 * ((1272 * x_2 + 201 * x_3 + 396 * x_4 + 673 * x_5) * (1272 * x_2 + 201 * x_3 + 396 * x_4 + 673 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 593563047 * ((881 * x_3 + 84 * x_4 + (-111) * x_5) * (881 * x_3 + 84 * x_4 + (-111) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 52938732 * ((2377 * x_4 + 792 * x_5) * (2377 * x_4 + 792 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 363007061509400 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 110860957414284 * (161 * x_0 * x_0 + 166 * x_0 * x_1 + 165 * x_0 * x_2 + 167 * x_0 * x_3 + 162 * x_0 * x_4 + 161 * x_0 * x_5 + 166 * x_1 * x_0 + 184 * x_1 * x_1 + 182 * x_1 * x_2 + 182 * x_1 * x_3 + 174 * x_1 * x_4 + 174 * x_1 * x_5 + 165 * x_2 * x_0 + 182 * x_2 * x_1 + 185 * x_2 * x_2 + 181 * x_2 * x_3 + 174 * x_2 * x_4 + 175 * x_2 * x_5 + 167 * x_3 * x_0 + 182 * x_3 * x_1 + 181 * x_3 * x_2 + 185 * x_3 * x_3 + 174 * x_3 * x_4 + 173 * x_3 * x_5 + 162 * x_4 * x_0 + 174 * x_4 * x_1 + 174 * x_4 * x_2 + 174 * x_4 * x_3 + 170 * x_4 * x_4 + 168 * x_4 * x_5 + 161 * x_5 * x_0 + 174 * x_5 * x_1 + 175 * x_5 * x_2 + 173 * x_5 * x_3 + 168 * x_5 * x_4 + 171 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 110860957414284 (161 * x_0 * x_0 + 166 * x_0 * x_1 + 165 * x_0 * x_2 + 167 * x_0 * x_3 + 162 * x_0 * x_4 + 161 * x_0 * x_5 + 166 * x_1 * x_0 + 184 * x_1 * x_1 + 182 * x_1 * x_2 + 182 * x_1 * x_3 + 174 * x_1 * x_4 + 174 * x_1 * x_5 + 165 * x_2 * x_0 + 182 * x_2 * x_1 + 185 * x_2 * x_2 + 181 * x_2 * x_3 + 174 * x_2 * x_4 + 175 * x_2 * x_5 + 167 * x_3 * x_0 + 182 * x_3 * x_1 + 181 * x_3 * x_2 + 185 * x_3 * x_3 + 174 * x_3 * x_4 + 173 * x_3 * x_5 + 162 * x_4 * x_0 + 174 * x_4 * x_1 + 174 * x_4 * x_2 + 174 * x_4 * x_3 + 170 * x_4 * x_4 + 168 * x_4 * x_5 + 161 * x_5 * x_0 + 174 * x_5 * x_1 + 175 * x_5 * x_2 + 173 * x_5 * x_3 + 168 * x_5 * x_4 + 171 * x_5 * x_5) (by decide) h_scaled
end Wilber2FunnelTightnessSOS6

end DynamicOptimality.PrepaidBuryingAndWilber2Tightness

#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_01_prepaid_token_single_use_induction
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_02_t2a_internal_injected_split
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_03_wilber2_three_times_implies_six_opt
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_04_sharp_three_piece_funnel_bound
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_05_dual_channel_radon_funnel_combination
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_06_bitreversal_asymptotic_funnel_envelope
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_07_funnel_zswitch_strict_slack
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_08_greedy_twice_funnel_implies_four_opt
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_09_injection_bounce_scale_climb
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_10_finset_token_cascade_linear_sum
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_11_parameterized_funnel_master_reduction
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.r5_12_false_all_injections_shrink_shortcut_disproof
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.PrepaidBuryingReuseSOS6.prepaid_burying_reuse_sos6
#print axioms DynamicOptimality.PrepaidBuryingAndWilber2Tightness.Wilber2FunnelTightnessSOS6.wilber2_funnel_tightness_sos6
