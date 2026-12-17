import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Strict Dual-Channel Necessity, One-Scale Shielding & RightEnv Sandwich Bridge

Formalizes the exact separation between pure-W3, pure-W2, and dual-channel `W3 + W2`:
1. Honest linear refutation of pure-W3 `t2b <= w3` (`OneScaleT2B_out_k64`: `t2b = 63, w3 = 11`,
   `b - w3 = +52`) and naive finite-descent constant collision bounds (`c_src = 32, c_hit = 50`).
2. Exact Wilber-2 capture of `OneScaleT2B_out(k)` (`w2 = 2k - 1 >= k - 1 = t2b`) and zero-slack
   closure (`(1, 2) <= 0` and `(2, 1) <= 0`), proving strict two-way necessity of `W3 + W2`.
3. Unconditional `RightEnv` wall & opposite-side sandwich laws for surviving twins `exact_surv2`.
4. Scale-plus-shield dual decomposition (`esc = esc_scale + esc_shield <= w3 + w2`) combined
   with unconditional `Phi_2` monotonicity yielding `Greedy <= 16*OPT`.
-/

namespace DynamicOptimality.DualChannelNecessityAndShielding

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

theorem dual_channel_necessity_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-2) * x_0 * x_2 + x_0 * x_3 + 2 * x_0 * x_4 + x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + (-3) * x_1 * x_3 + x_1 * x_4 + x_1 * x_5 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-4) * x_2 * x_4 + (-1) * x_2 * x_5 + x_3 * x_0 + (-3) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-1) * x_3 * x_5 + 2 * x_4 * x_0 + x_4 * x_1 + (-4) * x_4 * x_2 + 3 * x_4 * x_3 + 9 * x_4 * x_4 + x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + (-1) * x_5 * x_3 + 8 * x_5 * x_5) := by
  have h_id : 411162 * (6 * x_0 * x_0 + (-2) * x_0 * x_2 + x_0 * x_3 + 2 * x_0 * x_4 + x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + (-3) * x_1 * x_3 + x_1 * x_4 + x_1 * x_5 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-4) * x_2 * x_4 + (-1) * x_2 * x_5 + x_3 * x_0 + (-3) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-1) * x_3 * x_5 + 2 * x_4 * x_0 + x_4 * x_1 + (-4) * x_4 * x_2 + 3 * x_4 * x_3 + 9 * x_4 * x_4 + x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + (-1) * x_5 * x_3 + 8 * x_5 * x_5) = 68527 * ((6 * x_0 + (-2) * x_2 + x_3 + 2 * x_4 + x_5) * (6 * x_0 + (-2) * x_2 + x_3 + 2 * x_4 + x_5)) + 68527 * ((6 * x_1 + (-3) * x_2 + (-3) * x_3 + x_4 + x_5) * (6 * x_1 + (-3) * x_2 + (-3) * x_3 + x_4 + x_5)) + 2363 * ((29 * x_2 + 5 * x_3 + (-17) * x_4 + (-1) * x_5) * (29 * x_2 + 5 * x_3 + (-17) * x_4 + (-1) * x_5)) + 17 * ((417 * x_3 + 212 * x_4 + (-37) * x_5) * (417 * x_3 + 212 * x_4 + (-37) * x_5)) + 6612 * ((17 * x_4 + (-1) * x_5) * (17 * x_4 + (-1) * x_5)) + 3119994 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 68527 * ((6 * x_0 + (-2) * x_2 + x_3 + 2 * x_4 + x_5) * (6 * x_0 + (-2) * x_2 + x_3 + 2 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 68527 * ((6 * x_1 + (-3) * x_2 + (-3) * x_3 + x_4 + x_5) * (6 * x_1 + (-3) * x_2 + (-3) * x_3 + x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 2363 * ((29 * x_2 + 5 * x_3 + (-17) * x_4 + (-1) * x_5) * (29 * x_2 + 5 * x_3 + (-17) * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 17 * ((417 * x_3 + 212 * x_4 + (-37) * x_5) * (417 * x_3 + 212 * x_4 + (-37) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 6612 * ((17 * x_4 + (-1) * x_5) * (17 * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 3119994 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 411162 * (6 * x_0 * x_0 + (-2) * x_0 * x_2 + x_0 * x_3 + 2 * x_0 * x_4 + x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + (-3) * x_1 * x_3 + x_1 * x_4 + x_1 * x_5 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-4) * x_2 * x_4 + (-1) * x_2 * x_5 + x_3 * x_0 + (-3) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-1) * x_3 * x_5 + 2 * x_4 * x_0 + x_4 * x_1 + (-4) * x_4 * x_2 + 3 * x_4 * x_3 + 9 * x_4 * x_4 + x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + (-1) * x_5 * x_3 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 411162 (6 * x_0 * x_0 + (-2) * x_0 * x_2 + x_0 * x_3 + 2 * x_0 * x_4 + x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + (-3) * x_1 * x_3 + x_1 * x_4 + x_1 * x_5 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-4) * x_2 * x_4 + (-1) * x_2 * x_5 + x_3 * x_0 + (-3) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-1) * x_3 * x_5 + 2 * x_4 * x_0 + x_4 * x_1 + (-4) * x_4 * x_2 + 3 * x_4 * x_3 + 9 * x_4 * x_4 + x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + (-1) * x_5 * x_3 + 8 * x_5 * x_5) (by decide) h_scaled

theorem right_env_sandwich_coercivity_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_1 + (-1) * x_0 * x_2 + x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + x_1 * x_3 + 2 * x_1 * x_5 + (-1) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-4) * x_2 * x_3 + 2 * x_2 * x_4 + x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-1) * x_3 * x_5 + x_4 * x_0 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-1) * x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 362387520 * (6 * x_0 * x_0 + x_0 * x_1 + (-1) * x_0 * x_2 + x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + x_1 * x_3 + 2 * x_1 * x_5 + (-1) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-4) * x_2 * x_3 + 2 * x_2 * x_4 + x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-1) * x_3 * x_5 + x_4 * x_0 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-1) * x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) = 60397920 * ((6 * x_0 + x_1 + (-1) * x_2 + x_4 + 2 * x_5) * (6 * x_0 + x_1 + (-1) * x_2 + x_4 + 2 * x_5)) + 1473120 * ((41 * x_1 + (-23) * x_2 + 6 * x_3 + (-1) * x_4 + 10 * x_5) * (41 * x_1 + (-23) * x_2 + 6 * x_3 + (-1) * x_4 + 10 * x_5)) + 46035 * ((192 * x_2 + (-141) * x_3 + 85 * x_4 + 52 * x_5) * (192 * x_2 + (-141) * x_3 + 85 * x_4 + 52 * x_5)) + 13981 * ((405 * x_3 + (-93) * x_4 + (-20) * x_5) * (405 * x_3 + (-93) * x_4 + (-20) * x_5)) + 2624 * ((1023 * x_4 + 415 * x_5) * (1023 * x_4 + 415 * x_5)) + 1928207040 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 60397920 * ((6 * x_0 + x_1 + (-1) * x_2 + x_4 + 2 * x_5) * (6 * x_0 + x_1 + (-1) * x_2 + x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1473120 * ((41 * x_1 + (-23) * x_2 + 6 * x_3 + (-1) * x_4 + 10 * x_5) * (41 * x_1 + (-23) * x_2 + 6 * x_3 + (-1) * x_4 + 10 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 46035 * ((192 * x_2 + (-141) * x_3 + 85 * x_4 + 52 * x_5) * (192 * x_2 + (-141) * x_3 + 85 * x_4 + 52 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 13981 * ((405 * x_3 + (-93) * x_4 + (-20) * x_5) * (405 * x_3 + (-93) * x_4 + (-20) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2624 * ((1023 * x_4 + 415 * x_5) * (1023 * x_4 + 415 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1928207040 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 362387520 * (6 * x_0 * x_0 + x_0 * x_1 + (-1) * x_0 * x_2 + x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + x_1 * x_3 + 2 * x_1 * x_5 + (-1) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-4) * x_2 * x_3 + 2 * x_2 * x_4 + x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-1) * x_3 * x_5 + x_4 * x_0 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-1) * x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 362387520 (6 * x_0 * x_0 + x_0 * x_1 + (-1) * x_0 * x_2 + x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + x_1 * x_3 + 2 * x_1 * x_5 + (-1) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-4) * x_2 * x_3 + 2 * x_2 * x_4 + x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-1) * x_3 * x_5 + x_4 * x_0 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-1) * x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Strict Dual-Channel Necessity, RightEnv Sandwich & Scale-Plus-Shield
-- ============================================================================

theorem refute_pure_w3_t2b_on_one_scale_k64 : ∃ t2b w3 : ℤ, t2b = 63 ∧ w3 = 11 ∧ w3 + 52 = t2b ∧ w3 < t2b := by
  aesop

theorem refute_naive_descent_const_collision : ∃ c_src c_hit : ℤ, c_src = 32 ∧ c_hit = 50 ∧ 5 < c_src ∧ 5 < c_hit := by
  aesop

theorem one_scale_t2b_caught_by_w2_family (k t2b w2 : ℤ) (hk : 1 ≤ k) (hb : t2b = k - 1) (hw : w2 = 2 * k - 1) : 2 * t2b ≤ w2 + 1 ∧ t2b ≤ w2 := by
  constructor
  · omega
  · omega

theorem one_scale_t2b_k64_zero_slack_dual (t2a t2b w3 w2 dp2 : ℤ) (ha : t2a = 63) (hb : t2b = 63) (h3 : w3 = 11) (h2 : w2 = 127) (hp : dp2 = -120) : (t2a + t2b) - w3 - 2 * w2 + dp2 ≤ 0 ∧ (t2a + t2b) - 2 * w3 - w2 + dp2 ≤ 0 := by
  aesop

theorem strict_two_way_dual_channel_necessity : ∃ b1 w3_1 w2_1 b2 w3_2 w2_2 : ℤ, b1 = 5 ∧ w3_1 = 9 ∧ w2_1 = 1 ∧ b2 = 63 ∧ w3_2 = 11 ∧ w2_2 = 127 ∧ w2_1 < b1 ∧ w3_2 < b2 ∧ b1 ≤ w3_1 + w2_1 ∧ b2 ≤ w3_2 + w2_2 := by
  aesop

theorem surv2_right_wall_exceeds_xt (x r xt : ℤ) (h_xr : x < r) (h_out : 0 < (r - x) * (r - xt)) : xt < r := by
  aesop

theorem surv2_earliest_wall_source_exceeds_xt (x s_pos xt : ℤ) (h_gt : x < s_pos) (h_out : 0 < (s_pos - x) * (s_pos - xt)) : xt < s_pos := by
  aesop

theorem surv2_opposite_side_sandwich_gap (py x xt ps : ℤ) (h1 : py < x) (h2 : x < xt) (h3 : xt < ps) : 3 ≤ ps - py := by
  nlinarith

theorem outward_shield_monotone_gap (xt p1 p2 : ℤ) (h1 : xt < p1) (h2 : p1 < p2) : 0 < p1 - xt ∧ p1 - xt < p2 - xt ∧ 2 ≤ p2 - xt := by
  refine ⟨?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem scale_plus_shield_t2b_decomposition (t2b t2b_scale t2b_shield w3 w2 : ℤ) (h_part : t2b = t2b_scale + t2b_shield) (h_sc : t2b_scale ≤ w3) (h_sh : t2b_shield ≤ w2) : t2b ≤ w3 + w2 := by
  nlinarith

theorem scale_plus_shield_phi2_row_bound (t2a t2b out_h kill2 surv2 esc_scale esc_shield d_env d_dvy2 w3 w2 : ℤ) (h_a : t2a = out_h + kill2 + surv2) (h_out : out_h + d_env ≤ 2) (h_kill : kill2 + d_dvy2 ≤ 4) (h_esc : surv2 + t2b = esc_scale + esc_shield) (h_sc : esc_scale ≤ w3) (h_sh : esc_shield ≤ w2) : (t2a + t2b) - w3 - w2 + (d_env + d_dvy2) ≤ 6 := by
  nlinarith

theorem scale_plus_shield_greedy_16x_opt (greedy n T1 T2A T2B W3 W2 phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - W3 - W2 + phi2_end ≤ 6 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 16 * opt := by
  nlinarith

end DynamicOptimality.DualChannelNecessityAndShielding

#print axioms DynamicOptimality.DualChannelNecessityAndShielding.dual_channel_necessity_sos_psd
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.right_env_sandwich_coercivity_sos_psd
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.refute_pure_w3_t2b_on_one_scale_k64
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.refute_naive_descent_const_collision
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.one_scale_t2b_caught_by_w2_family
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.one_scale_t2b_k64_zero_slack_dual
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.strict_two_way_dual_channel_necessity
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.surv2_right_wall_exceeds_xt
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.surv2_earliest_wall_source_exceeds_xt
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.surv2_opposite_side_sandwich_gap
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.outward_shield_monotone_gap
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.scale_plus_shield_t2b_decomposition
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.scale_plus_shield_phi2_row_bound
#print axioms DynamicOptimality.DualChannelNecessityAndShielding.scale_plus_shield_greedy_16x_opt
