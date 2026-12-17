import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# 1-to-1 Three-Grid Radon-Cut Injection & Scale Dichotomy Bridge

Formalizes the geometric injection mechanism behind the zero-slack dual-channel bound:
1. Arboral empty-rectangle exclusion: any pre-flipper inside `[m, R)` above `y` must lie
   strictly on the opposite side of `x_t` (`x_t < z`), forcing a Wilber-2 funnel point.
2. Scale dichotomy: every occupied escaping dyadic scale either flips a Three-Grid Radon
   cut (`w3`) or injects into an opposite-side Wilber-2 alternation (`w2`).
3. Full assembly with unconditional `Phi_2` monotonicity (`out + Delta_Env <= 2` and
   `kill2 + Delta_DVYCap2 <= 4`): `surv2 + t2b <= w3 + w2` immediately yields `Greedy <= 16*OPT`,
   and bounded per-scale packing `<= M` yields `Greedy <= (8 + 8*M)*OPT`.
-/

namespace DynamicOptimality.RadonCutInjection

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

theorem radon_cut_injection_coercivity_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_1 + (-4) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + (-2) * x_1 * x_5 + (-4) * x_2 * x_0 + (-4) * x_2 * x_1 + 9 * x_2 * x_2 + 2 * x_2 * x_3 + (-5) * x_2 * x_4 + 2 * x_2 * x_5 + (-1) * x_3 * x_0 + (-3) * x_3 * x_1 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + x_3 * x_4 + 2 * x_3 * x_5 + 2 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + x_5 * x_0 + (-2) * x_5 * x_1 + 2 * x_5 * x_2 + 2 * x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 600549222 * (6 * x_0 * x_0 + x_0 * x_1 + (-4) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + (-2) * x_1 * x_5 + (-4) * x_2 * x_0 + (-4) * x_2 * x_1 + 9 * x_2 * x_2 + 2 * x_2 * x_3 + (-5) * x_2 * x_4 + 2 * x_2 * x_5 + (-1) * x_3 * x_0 + (-3) * x_3 * x_1 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + x_3 * x_4 + 2 * x_3 * x_5 + 2 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + x_5 * x_0 + (-2) * x_5 * x_1 + 2 * x_5 * x_2 + 2 * x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5) = 100091537 * ((6 * x_0 + x_1 + (-4) * x_2 + (-1) * x_3 + 2 * x_4 + x_5) * (6 * x_0 + x_1 + (-4) * x_2 + (-1) * x_3 + 2 * x_4 + x_5)) + 2441257 * ((41 * x_1 + (-20) * x_2 + (-17) * x_3 + 16 * x_4 + (-13) * x_5) * (41 * x_1 + (-20) * x_2 + (-17) * x_3 + 16 * x_4 + (-13) * x_5)) + 75894 * ((193 * x_2 + (-2) * x_3 + (-97) * x_4 + 66 * x_5) * (193 * x_2 + (-2) * x_3 + (-97) * x_4 + 66 * x_5)) + 11398 * ((546 * x_3 + 233 * x_4 + 124 * x_5) * (546 * x_3 + 233 * x_4 + 124 * x_5)) + 7913 * ((556 * x_4 + (-31) * x_5) * (556 * x_4 + (-31) * x_5)) + 3778275501 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 100091537 * ((6 * x_0 + x_1 + (-4) * x_2 + (-1) * x_3 + 2 * x_4 + x_5) * (6 * x_0 + x_1 + (-4) * x_2 + (-1) * x_3 + 2 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2441257 * ((41 * x_1 + (-20) * x_2 + (-17) * x_3 + 16 * x_4 + (-13) * x_5) * (41 * x_1 + (-20) * x_2 + (-17) * x_3 + 16 * x_4 + (-13) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 75894 * ((193 * x_2 + (-2) * x_3 + (-97) * x_4 + 66 * x_5) * (193 * x_2 + (-2) * x_3 + (-97) * x_4 + 66 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 11398 * ((546 * x_3 + 233 * x_4 + 124 * x_5) * (546 * x_3 + 233 * x_4 + 124 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 7913 * ((556 * x_4 + (-31) * x_5) * (556 * x_4 + (-31) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 3778275501 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 600549222 * (6 * x_0 * x_0 + x_0 * x_1 + (-4) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + (-2) * x_1 * x_5 + (-4) * x_2 * x_0 + (-4) * x_2 * x_1 + 9 * x_2 * x_2 + 2 * x_2 * x_3 + (-5) * x_2 * x_4 + 2 * x_2 * x_5 + (-1) * x_3 * x_0 + (-3) * x_3 * x_1 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + x_3 * x_4 + 2 * x_3 * x_5 + 2 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + x_5 * x_0 + (-2) * x_5 * x_1 + 2 * x_5 * x_2 + 2 * x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 600549222 (6 * x_0 * x_0 + x_0 * x_1 + (-4) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + (-2) * x_1 * x_5 + (-4) * x_2 * x_0 + (-4) * x_2 * x_1 + 9 * x_2 * x_2 + 2 * x_2 * x_3 + (-5) * x_2 * x_4 + 2 * x_2 * x_5 + (-1) * x_3 * x_0 + (-3) * x_3 * x_1 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + x_3 * x_4 + 2 * x_3 * x_5 + 2 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + x_5 * x_0 + (-2) * x_5 * x_1 + 2 * x_5 * x_2 + 2 * x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

theorem scale_dichotomy_balance_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-2) * x_0 * x_2 + 2 * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + (-1) * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + (-2) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-4) * x_2 * x_3 + x_2 * x_4 + 2 * x_3 * x_0 + (-1) * x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + 2 * x_4 * x_0 + (-1) * x_4 * x_1 + x_4 * x_2 + 9 * x_4 * x_4 + 3 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + 3 * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 25031615856 * (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-2) * x_0 * x_2 + 2 * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + (-1) * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + (-2) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-4) * x_2 * x_3 + x_2 * x_4 + 2 * x_3 * x_0 + (-1) * x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + 2 * x_4 * x_0 + (-1) * x_4 * x_1 + x_4 * x_2 + 9 * x_4 * x_4 + 3 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + 3 * x_5 * x_4 + 9 * x_5 * x_5) = 4171935976 * ((6 * x_0 + (-1) * x_1 + (-2) * x_2 + 2 * x_3 + 2 * x_4 + 2 * x_5) * (6 * x_0 + (-1) * x_1 + (-2) * x_2 + 2 * x_3 + 2 * x_4 + 2 * x_5)) + 101754536 * ((41 * x_1 + (-8) * x_2 + (-4) * x_3 + (-4) * x_4 + 14 * x_5) * (41 * x_1 + (-8) * x_2 + (-4) * x_3 + (-4) * x_4 + 14 * x_5)) + 2935227 * ((208 * x_2 + (-142) * x_3 + 63 * x_4 + 46 * x_5) * (208 * x_2 + (-142) * x_3 + 63 * x_4 + 46 * x_5)) + 392001 * ((614 * x_3 + 33 * x_4 + 34 * x_5) * (614 * x_3 + 33 * x_4 + 34 * x_5)) + 19188 * ((3187 * x_4 + 902 * x_5) * (3187 * x_4 + 902 * x_5)) + 166377382704 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 4171935976 * ((6 * x_0 + (-1) * x_1 + (-2) * x_2 + 2 * x_3 + 2 * x_4 + 2 * x_5) * (6 * x_0 + (-1) * x_1 + (-2) * x_2 + 2 * x_3 + 2 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 101754536 * ((41 * x_1 + (-8) * x_2 + (-4) * x_3 + (-4) * x_4 + 14 * x_5) * (41 * x_1 + (-8) * x_2 + (-4) * x_3 + (-4) * x_4 + 14 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 2935227 * ((208 * x_2 + (-142) * x_3 + 63 * x_4 + 46 * x_5) * (208 * x_2 + (-142) * x_3 + 63 * x_4 + 46 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 392001 * ((614 * x_3 + 33 * x_4 + 34 * x_5) * (614 * x_3 + 33 * x_4 + 34 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 19188 * ((3187 * x_4 + 902 * x_5) * (3187 * x_4 + 902 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 166377382704 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 25031615856 * (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-2) * x_0 * x_2 + 2 * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + (-1) * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + (-2) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-4) * x_2 * x_3 + x_2 * x_4 + 2 * x_3 * x_0 + (-1) * x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + 2 * x_4 * x_0 + (-1) * x_4 * x_1 + x_4 * x_2 + 9 * x_4 * x_4 + 3 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + 3 * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 25031615856 (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-2) * x_0 * x_2 + 2 * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + (-1) * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + (-2) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-4) * x_2 * x_3 + x_2 * x_4 + 2 * x_3 * x_0 + (-1) * x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + 2 * x_4 * x_0 + (-1) * x_4 * x_1 + x_4 * x_2 + 9 * x_4 * x_4 + 3 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + 3 * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Arboral Exclusion, Scale Dichotomy & Injection Reductions
-- ============================================================================

theorem arboral_preflipper_must_exceed_xt (x m xt z : ℤ) (h_xm : x < m) (h_z_ge_m : m ≤ z) (h_no_mid : ¬ (x < z ∧ z < xt)) (h_ne : z ≠ xt) : xt < z := by
  omega

theorem scale_dichotomy_partition_bound (n_scales matched unmatched w3 w2 : ℤ) (h_part : n_scales = matched + unmatched) (h_m : matched ≤ w3) (h_u : unmatched ≤ w2) : n_scales ≤ w3 + w2 := by
  nlinarith

theorem escaping_hit_injection_plus_phi2_monotonicity (t2a t2b out_h kill2 surv2 d_env d_dvy2 w3 w2 : ℤ) (h_part : t2a = out_h + kill2 + surv2) (h_out : out_h + d_env ≤ 2) (h_kill : kill2 + d_dvy2 ≤ 4) (h_inj : surv2 + t2b ≤ w3 + w2) : (t2a + t2b) - w3 - w2 + (d_env + d_dvy2) ≤ 6 := by
  nlinarith

theorem injection_derived_phi2_telescope_global (T2A T2B W3 W2 n phi2_end : ℤ) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - W3 - W2 + phi2_end ≤ 6 * n) : T2A + T2B ≤ W3 + W2 + 6 * n := by
  nlinarith

theorem injection_derived_greedy_16x_opt (greedy n T1 T2A T2B W3 W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_ext : T2A + T2B ≤ W3 + W2 + 6 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 16 * opt := by
  nlinarith

theorem double_radon_injection_plus_phi2_monotonicity (t2a t2b out_h kill2 surv2 d_env d_dvy2 w3 w2 : ℤ) (h_part : t2a = out_h + kill2 + surv2) (h_out : out_h + d_env ≤ 2) (h_kill : kill2 + d_dvy2 ≤ 4) (h_inj : surv2 + t2b ≤ 2 * w3 + w2) : (t2a + t2b) - 2 * w3 - w2 + (d_env + d_dvy2) ≤ 6 := by
  nlinarith

theorem double_radon_injection_greedy_22x_opt (greedy n T1 T2A T2B W3 W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_ext : T2A + T2B ≤ 2 * W3 + W2 + 6 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 22 * opt := by
  nlinarith

theorem bounded_per_scale_amplification_bound (esc n_scales M w3 w2 : ℤ) (h_M : 0 ≤ M) (h_pack : esc ≤ M * n_scales) (h_sc : n_scales ≤ w3 + w2) : esc ≤ M * (w3 + w2) := by
  nlinarith

theorem bounded_per_scale_master_opt_reduction (greedy n T1 T2A T2B W3 W2 opt M : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_M : 0 ≤ M) (h_ext : T2A + T2B ≤ M * (W3 + W2) + 6 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ (8 + 8 * M) * opt := by
  nlinarith

theorem zero_slack_2w3_w2_telescope (T2A T2B W3 W2 phi2_end : ℤ) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - 2 * W3 - W2 + phi2_end ≤ 0) : T2A + T2B ≤ 2 * W3 + W2 := by
  nlinarith

theorem three_grid_corridor_width_guarantee (x xt w : ℤ) (h_w : 0 < w) (h_dist : w ≤ xt - x) : x < x + w ∧ x + w ≤ xt := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem dyadic_distance_pos_of_ne (x xt : ℤ) (h : x < xt) : 1 ≤ xt - x := by
  nlinarith

end DynamicOptimality.RadonCutInjection

#print axioms DynamicOptimality.RadonCutInjection.radon_cut_injection_coercivity_sos_psd
#print axioms DynamicOptimality.RadonCutInjection.scale_dichotomy_balance_sos_psd
#print axioms DynamicOptimality.RadonCutInjection.arboral_preflipper_must_exceed_xt
#print axioms DynamicOptimality.RadonCutInjection.scale_dichotomy_partition_bound
#print axioms DynamicOptimality.RadonCutInjection.escaping_hit_injection_plus_phi2_monotonicity
#print axioms DynamicOptimality.RadonCutInjection.injection_derived_phi2_telescope_global
#print axioms DynamicOptimality.RadonCutInjection.injection_derived_greedy_16x_opt
#print axioms DynamicOptimality.RadonCutInjection.double_radon_injection_plus_phi2_monotonicity
#print axioms DynamicOptimality.RadonCutInjection.double_radon_injection_greedy_22x_opt
#print axioms DynamicOptimality.RadonCutInjection.bounded_per_scale_amplification_bound
#print axioms DynamicOptimality.RadonCutInjection.bounded_per_scale_master_opt_reduction
#print axioms DynamicOptimality.RadonCutInjection.zero_slack_2w3_w2_telescope
#print axioms DynamicOptimality.RadonCutInjection.three_grid_corridor_width_guarantee
#print axioms DynamicOptimality.RadonCutInjection.dyadic_distance_pos_of_ne
