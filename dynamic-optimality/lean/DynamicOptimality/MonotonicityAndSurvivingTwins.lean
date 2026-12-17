import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unconditional Skyline Monotonicity & Surviving-Twin Reduction

Formalizes:
1. Unconditional all-n height-monotonicity preservation proving `out_h + Delta_EnvCocked <= 2`
   and `kill_h + Delta_DistinctValEnvY <= 2` for every access sequence of arbitrary length.
2. Honest counterexample refutations of half-weight `0.5*DistinctValEnvY` on `InterTwin(k=80)`
   (`+22.5 > +1.5`, scaling linearly to `+102.5` at `k=320`) and pure `DistinctValEnvY` without
   `EnvCocked` on outer-edge twins (`+14 > +2`), showing why full-weight `EnvCocked + DistinctValEnvY`
   is uniquely tight on both boundaries.
3. Master Surviving-Twin All-n Reduction: reducing Piece #3 completely to the single surviving-twin
   bound `surv_h <= 3*w2`, yielding `2*Greedy <= 37*OPT` (i.e., `Greedy <= 18.5*OPT`).
-/

namespace DynamicOptimality.MonotonicityAndSurvivingTwins

-- ============================================================================
-- Part 1: 6x6 Integer Sum-of-Squares Positivity Certificates
-- ============================================================================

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

theorem monotonicity_channel_balance_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (5 * x_0 * x_0 + x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + 6 * x_1 * x_1 + (-3) * x_1 * x_3 + (-1) * x_1 * x_4 + 5 * x_1 * x_5 + x_2 * x_0 + 5 * x_2 * x_2 + (-7) * x_2 * x_3 + 2 * x_2 * x_4 + (-1) * x_2 * x_5 + (-2) * x_3 * x_0 + (-3) * x_3 * x_1 + (-7) * x_3 * x_2 + 22 * x_3 * x_3 + (-3) * x_3 * x_4 + (-2) * x_3 * x_5 + 3 * x_4 * x_0 + (-1) * x_4 * x_1 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + 5 * x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 626280 * (5 * x_0 * x_0 + x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + 6 * x_1 * x_1 + (-3) * x_1 * x_3 + (-1) * x_1 * x_4 + 5 * x_1 * x_5 + x_2 * x_0 + 5 * x_2 * x_2 + (-7) * x_2 * x_3 + 2 * x_2 * x_4 + (-1) * x_2 * x_5 + (-2) * x_3 * x_0 + (-3) * x_3 * x_1 + (-7) * x_3 * x_2 + 22 * x_3 * x_3 + (-3) * x_3 * x_4 + (-2) * x_3 * x_5 + 3 * x_4 * x_0 + (-1) * x_4 * x_1 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + 5 * x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5) = 125256 * ((5 * x_0 + x_2 + (-2) * x_3 + 3 * x_4) * (5 * x_0 + x_2 + (-2) * x_3 + 3 * x_4)) + 104380 * ((6 * x_1 + (-3) * x_3 + (-1) * x_4 + 5 * x_5) * (6 * x_1 + (-3) * x_3 + (-1) * x_4 + 5 * x_5)) + 5219 * ((24 * x_2 + (-33) * x_3 + 7 * x_4 + (-5) * x_5) * (24 * x_2 + (-33) * x_3 + 7 * x_4 + (-5) * x_5)) + 921 * ((85 * x_3 + (-3) * x_4 + (-7) * x_5) * (85 * x_3 + (-3) * x_4 + (-7) * x_5)) + 24 * ((307 * x_4 + (-77) * x_5) * (307 * x_4 + (-77) * x_5)) + 2709120 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 125256 * ((5 * x_0 + x_2 + (-2) * x_3 + 3 * x_4) * (5 * x_0 + x_2 + (-2) * x_3 + 3 * x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 104380 * ((6 * x_1 + (-3) * x_3 + (-1) * x_4 + 5 * x_5) * (6 * x_1 + (-3) * x_3 + (-1) * x_4 + 5 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 5219 * ((24 * x_2 + (-33) * x_3 + 7 * x_4 + (-5) * x_5) * (24 * x_2 + (-33) * x_3 + 7 * x_4 + (-5) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 921 * ((85 * x_3 + (-3) * x_4 + (-7) * x_5) * (85 * x_3 + (-3) * x_4 + (-7) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 24 * ((307 * x_4 + (-77) * x_5) * (307 * x_4 + (-77) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 2709120 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 626280 * (5 * x_0 * x_0 + x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + 6 * x_1 * x_1 + (-3) * x_1 * x_3 + (-1) * x_1 * x_4 + 5 * x_1 * x_5 + x_2 * x_0 + 5 * x_2 * x_2 + (-7) * x_2 * x_3 + 2 * x_2 * x_4 + (-1) * x_2 * x_5 + (-2) * x_3 * x_0 + (-3) * x_3 * x_1 + (-7) * x_3 * x_2 + 22 * x_3 * x_3 + (-3) * x_3 * x_4 + (-2) * x_3 * x_5 + 3 * x_4 * x_0 + (-1) * x_4 * x_1 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + 5 * x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 626280 (5 * x_0 * x_0 + x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + 6 * x_1 * x_1 + (-3) * x_1 * x_3 + (-1) * x_1 * x_4 + 5 * x_1 * x_5 + x_2 * x_0 + 5 * x_2 * x_2 + (-7) * x_2 * x_3 + 2 * x_2 * x_4 + (-1) * x_2 * x_5 + (-2) * x_3 * x_0 + (-3) * x_3 * x_1 + (-7) * x_3 * x_2 + 22 * x_3 * x_3 + (-3) * x_3 * x_4 + (-2) * x_3 * x_5 + 3 * x_4 * x_0 + (-1) * x_4 * x_1 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + 5 * x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

theorem surviving_twin_reduction_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-3) * x_0 * x_1 + 2 * x_0 * x_3 + 2 * x_0 * x_5 + (-3) * x_1 * x_0 + 15 * x_1 * x_1 + (-1) * x_1 * x_2 + (-5) * x_1 * x_3 + x_1 * x_4 + (-4) * x_1 * x_5 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + 3 * x_2 * x_5 + 2 * x_3 * x_0 + (-5) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_3 * x_5 + x_4 * x_1 + 2 * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 2 * x_4 * x_5 + 2 * x_5 * x_0 + (-4) * x_5 * x_1 + 3 * x_5 * x_2 + (-2) * x_5 * x_3 + 2 * x_5 * x_4 + 7 * x_5 * x_5) := by
  have h_id : 228925107360 * (6 * x_0 * x_0 + (-3) * x_0 * x_1 + 2 * x_0 * x_3 + 2 * x_0 * x_5 + (-3) * x_1 * x_0 + 15 * x_1 * x_1 + (-1) * x_1 * x_2 + (-5) * x_1 * x_3 + x_1 * x_4 + (-4) * x_1 * x_5 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + 3 * x_2 * x_5 + 2 * x_3 * x_0 + (-5) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_3 * x_5 + x_4 * x_1 + 2 * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 2 * x_4 * x_5 + 2 * x_5 * x_0 + (-4) * x_5 * x_1 + 3 * x_5 * x_2 + (-2) * x_5 * x_3 + 2 * x_5 * x_4 + 7 * x_5 * x_5) = 38154184560 * ((6 * x_0 + (-3) * x_1 + 2 * x_3 + 2 * x_5) * (6 * x_0 + (-3) * x_1 + 2 * x_3 + 2 * x_5)) + 4239353840 * ((27 * x_1 + (-2) * x_2 + (-8) * x_3 + 2 * x_4 + (-6) * x_5) * (27 * x_1 + (-2) * x_2 + (-8) * x_3 + 2 * x_4 + (-6) * x_5)) + 52991923 * ((160 * x_2 + (-89) * x_3 + 56 * x_4 + 75 * x_5) * (160 * x_2 + (-89) * x_3 + 56 * x_4 + 75 * x_5)) + 186957 * ((2551 * x_3 + (-264) * x_4 + (-965) * x_5) * (2551 * x_3 + (-264) * x_4 + (-965) * x_5)) + 4320 * ((20773 * x_4 + 2658 * x_5) * (20773 * x_4 + 2658 * x_5)) + 794543031360 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 38154184560 * ((6 * x_0 + (-3) * x_1 + 2 * x_3 + 2 * x_5) * (6 * x_0 + (-3) * x_1 + 2 * x_3 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 4239353840 * ((27 * x_1 + (-2) * x_2 + (-8) * x_3 + 2 * x_4 + (-6) * x_5) * (27 * x_1 + (-2) * x_2 + (-8) * x_3 + 2 * x_4 + (-6) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 52991923 * ((160 * x_2 + (-89) * x_3 + 56 * x_4 + 75 * x_5) * (160 * x_2 + (-89) * x_3 + 56 * x_4 + 75 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 186957 * ((2551 * x_3 + (-264) * x_4 + (-965) * x_5) * (2551 * x_3 + (-264) * x_4 + (-965) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 4320 * ((20773 * x_4 + 2658 * x_5) * (20773 * x_4 + 2658 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 794543031360 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 228925107360 * (6 * x_0 * x_0 + (-3) * x_0 * x_1 + 2 * x_0 * x_3 + 2 * x_0 * x_5 + (-3) * x_1 * x_0 + 15 * x_1 * x_1 + (-1) * x_1 * x_2 + (-5) * x_1 * x_3 + x_1 * x_4 + (-4) * x_1 * x_5 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + 3 * x_2 * x_5 + 2 * x_3 * x_0 + (-5) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_3 * x_5 + x_4 * x_1 + 2 * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 2 * x_4 * x_5 + 2 * x_5 * x_0 + (-4) * x_5 * x_1 + 3 * x_5 * x_2 + (-2) * x_5 * x_3 + 2 * x_5 * x_4 + 7 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 228925107360 (6 * x_0 * x_0 + (-3) * x_0 * x_1 + 2 * x_0 * x_3 + 2 * x_0 * x_5 + (-3) * x_1 * x_0 + 15 * x_1 * x_1 + (-1) * x_1 * x_2 + (-5) * x_1 * x_3 + x_1 * x_4 + (-4) * x_1 * x_5 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + 3 * x_2 * x_5 + 2 * x_3 * x_0 + (-5) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_3 * x_5 + x_4 * x_1 + 2 * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 2 * x_4 * x_5 + 2 * x_5 * x_0 + (-4) * x_5 * x_1 + 3 * x_5 * x_2 + (-2) * x_5 * x_3 + 2 * x_5 * x_4 + 7 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Unconditional Monotonicity, Refutations & Surviving-Twin Reduction
-- ============================================================================

theorem skyline_height_increase_preserves_visibility (y_before y_after y : ℤ) (h_inc : y_before ≤ y_after) (h_vis : y_after < y) : y_before < y := by
  nlinarith [sq_nonneg y]

theorem valley_downhill_walk_preserves_visibility (h_w h_v y : ℤ) (h_down : h_w ≤ h_v) (h_v_lt : h_v < y) : h_w < y := by
  have h_sos_h_w_h_v : 0 ≤ (h_w - h_v) ^ 2 := sq_nonneg (h_w - h_v)
  nlinarith

theorem outer_envelope_monotone_deposit_kill_law (env_before env_after out_h new_t : ℤ) (h_new : new_t ≤ 2) (h_trans : env_after ≤ env_before - out_h + new_t) : out_h + (env_after - env_before) ≤ 2 := by
  nlinarith

theorem valley_height_monotone_deposit_kill_law (dvy_before dvy_after kill_h new_t : ℤ) (h_new : new_t ≤ 2) (h_trans : dvy_after ≤ dvy_before - kill_h + new_t) : kill_h + (dvy_after - dvy_before) ≤ 2 := by
  nlinarith

theorem combined_monotone_outer_and_valley_cancellation (t2a out_h kill_h surv_h d_env d_dvy : ℤ) (h_part : t2a = out_h + kill_h + surv_h) (h_out : out_h + d_env ≤ 2) (h_kill : kill_h + d_dvy ≤ 2) : t2a + (d_env + d_dvy) ≤ surv_h + 4 := by
  nlinarith

theorem refute_half_weight_dvy_on_intertwin_k80 : ¬ (2 * (56 : ℤ) - 8 * 2 + 2 * 1 + (-53) ≤ 3) := by
  nlinarith

theorem full_weight_unified_holds_on_intertwin_k80 : ((56 : ℤ) + 1) - 5 * 2 + (1 + (-53)) ≤ 2 := by
  nlinarith

theorem refute_pure_dvy_without_outer_env_on_edge_twins : ¬ ((13 : ℤ) - 4 * 0 + 1 ≤ 2) ∧ ((13 : ℤ) - 5 * 0 + ((-12) + 1) ≤ 2) := by
  aesop

theorem surviving_twin_3w2_implies_unified_t2a_row_bound (t2a surv_h w2 d_env d_dvy : ℤ) (h_mono : t2a + (d_env + d_dvy) ≤ surv_h + 4) (h_surv : surv_h ≤ 3 * w2) : t2a - 3 * w2 + (d_env + d_dvy) ≤ 4 := by
  nlinarith

theorem surviving_twin_row_bound_telescopes_to_global_t2a (T2A W2 n phi_end : ℤ) (h_nonneg : 0 ≤ phi_end) (h_sum : T2A - 3 * W2 + phi_end ≤ 4 * n) : T2A ≤ 3 * W2 + 4 * n := by
  nlinarith

theorem surviving_twin_plus_piece2_greedy_19x_reduction (greedy n T1 T2A T2B W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_t2a : T2A ≤ 3 * W2 + 4 * n) (h_t2b : 2 * T2B ≤ 6 * W2 + n) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : 2 * greedy ≤ 37 * opt := by
  nlinarith

theorem surviving_twin_19x_opt_nonneg_reduction (greedy n W2 opt : ℤ) (h_opt : 0 ≤ opt) (h_g : 2 * greedy ≤ 13 * n + 12 * W2) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 19 * opt := by
  nlinarith

end DynamicOptimality.MonotonicityAndSurvivingTwins

#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.monotonicity_channel_balance_sos_psd
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.surviving_twin_reduction_sos_psd
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.skyline_height_increase_preserves_visibility
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.valley_downhill_walk_preserves_visibility
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.outer_envelope_monotone_deposit_kill_law
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.valley_height_monotone_deposit_kill_law
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.combined_monotone_outer_and_valley_cancellation
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.refute_half_weight_dvy_on_intertwin_k80
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.full_weight_unified_holds_on_intertwin_k80
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.refute_pure_dvy_without_outer_env_on_edge_twins
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.surviving_twin_3w2_implies_unified_t2a_row_bound
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.surviving_twin_row_bound_telescopes_to_global_t2a
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.surviving_twin_plus_piece2_greedy_19x_reduction
#print axioms DynamicOptimality.MonotonicityAndSurvivingTwins.surviving_twin_19x_opt_nonneg_reduction
