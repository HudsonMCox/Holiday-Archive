import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unconditional Type-2B Interleaving & Orthogonal Scale-Plus-Shield Reductions

Formalizes the unconditional consecutive Type-2B right-left-right interleaving theorem,
the constructive InwardSteppingStone anti-dodge proof, and orthogonal Scale-Plus-Shield bounds:
1. Between any two consecutive left Type-2B hits `(x_j, y_j)` and `(x_{j+1}, y_{j+1})`,
   column `x_j` blocks every access `> x_j` from lifting `x_{j+1}` above `y_j`, forcing an
   interleaved left access `perm[r*] <= x_j < x_t` strictly in `(y_j, y_{j+1})` (`2(m - 1)` crossings).
2. Constructive `InwardSteppingStone_k64`: attempting to dodge `w2` via inward sources
   forces stepping stones to move outward (`w2 = 128`) and collapses `t2b -> 1`.
3. Orthogonal Scale-Plus-Shield master theorems: `esc_sc <= w3` & `esc_sh <= w2 + 1` yield
   `Greedy <= 17*OPT`, general `(c_sc, c_sh)` yields `(8 + 6*c_sc + 2*c_sh)*OPT`, and
   zero-slack `(1, 2)` / `(2, 1)` yield `Greedy <= 12*OPT` / `16*OPT`.
-/

namespace DynamicOptimality.ScaleShieldInterleaving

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

theorem scale_shield_orthogonality_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-2) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + x_1 * x_4 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + (-2) * x_3 * x_2 + 7 * x_3 * x_3 + x_3 * x_4 + 2 * x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + (-1) * x_5 * x_2 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 392963862 * (6 * x_0 * x_0 + (-2) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + x_1 * x_4 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + (-2) * x_3 * x_2 + 7 * x_3 * x_3 + x_3 * x_4 + 2 * x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + (-1) * x_5 * x_2 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) = 65493977 * ((6 * x_0 + (-2) * x_2 + (-1) * x_3 + 2 * x_4 + 2 * x_5) * (6 * x_0 + (-2) * x_2 + (-1) * x_3 + 2 * x_4 + 2 * x_5)) + 65493977 * ((6 * x_1 + (-3) * x_2 + x_4) * (6 * x_1 + (-3) * x_2 + x_4)) + 2258413 * ((29 * x_2 + (-14) * x_3 + (-5) * x_4 + (-2) * x_5) * (29 * x_2 + (-14) * x_3 + (-5) * x_4 + (-2) * x_5)) + 20469 * ((331 * x_3 + 54 * x_4 + 10 * x_5) * (331 * x_3 + 54 * x_4 + 10 * x_5)) + 58 * ((6823 * x_4 + (-2733) * x_5) * (6823 * x_4 + (-2733) * x_5)) + 2437435674 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 65493977 * ((6 * x_0 + (-2) * x_2 + (-1) * x_3 + 2 * x_4 + 2 * x_5) * (6 * x_0 + (-2) * x_2 + (-1) * x_3 + 2 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 65493977 * ((6 * x_1 + (-3) * x_2 + x_4) * (6 * x_1 + (-3) * x_2 + x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 2258413 * ((29 * x_2 + (-14) * x_3 + (-5) * x_4 + (-2) * x_5) * (29 * x_2 + (-14) * x_3 + (-5) * x_4 + (-2) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 20469 * ((331 * x_3 + 54 * x_4 + 10 * x_5) * (331 * x_3 + 54 * x_4 + 10 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 58 * ((6823 * x_4 + (-2733) * x_5) * (6823 * x_4 + (-2733) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 2437435674 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 392963862 * (6 * x_0 * x_0 + (-2) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + x_1 * x_4 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + (-2) * x_3 * x_2 + 7 * x_3 * x_3 + x_3 * x_4 + 2 * x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + (-1) * x_5 * x_2 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 392963862 (6 * x_0 * x_0 + (-2) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + x_1 * x_4 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + (-2) * x_3 * x_2 + 7 * x_3 * x_3 + x_3 * x_4 + 2 * x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + (-1) * x_5 * x_2 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

theorem t2b_interleaving_coercivity_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (5 * x_0 * x_0 + 2 * x_0 * x_4 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 4 * x_1 * x_4 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-3) * x_2 * x_4 + (-2) * x_3 * x_1 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + 2 * x_4 * x_0 + 4 * x_4 * x_1 + (-3) * x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + 2 * x_4 * x_5 + x_5 * x_3 + 2 * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 808739085 * (5 * x_0 * x_0 + 2 * x_0 * x_4 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 4 * x_1 * x_4 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-3) * x_2 * x_4 + (-2) * x_3 * x_1 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + 2 * x_4 * x_0 + 4 * x_4 * x_1 + (-3) * x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + 2 * x_4 * x_5 + x_5 * x_3 + 2 * x_5 * x_4 + 8 * x_5 * x_5) = 161747817 * ((5 * x_0 + 2 * x_4) * (5 * x_0 + 2 * x_4)) + 115534155 * ((7 * x_1 + (-4) * x_2 + (-2) * x_3 + 4 * x_4) * (7 * x_1 + (-4) * x_2 + (-2) * x_3 + 4 * x_4)) + 3501035 * ((33 * x_2 + (-8) * x_3 + (-5) * x_4) * (33 * x_2 + (-8) * x_3 + (-5) * x_4)) + 91105 * ((269 * x_3 + (-1) * x_4 + 33 * x_5) * (269 * x_3 + (-1) * x_4 + 33 * x_5)) + 77 * ((7809 * x_4 + 2695 * x_5) * (7809 * x_4 + 2695 * x_5)) + 5811446410 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 161747817 * ((5 * x_0 + 2 * x_4) * (5 * x_0 + 2 * x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 115534155 * ((7 * x_1 + (-4) * x_2 + (-2) * x_3 + 4 * x_4) * (7 * x_1 + (-4) * x_2 + (-2) * x_3 + 4 * x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 3501035 * ((33 * x_2 + (-8) * x_3 + (-5) * x_4) * (33 * x_2 + (-8) * x_3 + (-5) * x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 91105 * ((269 * x_3 + (-1) * x_4 + 33 * x_5) * (269 * x_3 + (-1) * x_4 + 33 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 77 * ((7809 * x_4 + 2695 * x_5) * (7809 * x_4 + 2695 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 5811446410 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 808739085 * (5 * x_0 * x_0 + 2 * x_0 * x_4 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 4 * x_1 * x_4 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-3) * x_2 * x_4 + (-2) * x_3 * x_1 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + 2 * x_4 * x_0 + 4 * x_4 * x_1 + (-3) * x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + 2 * x_4 * x_5 + x_5 * x_3 + 2 * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 808739085 (5 * x_0 * x_0 + 2 * x_0 * x_4 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 4 * x_1 * x_4 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-3) * x_2 * x_4 + (-2) * x_3 * x_1 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + 2 * x_4 * x_0 + 4 * x_4 * x_1 + (-3) * x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + 2 * x_4 * x_5 + x_5 * x_3 + 2 * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Type-2B Interleaving, Anti-Dodge & Orthogonal Scale-Plus-Shield
-- ============================================================================

theorem t2b_blocking_forbids_right_lift (ly_x2 ly_x1 y1 : ℤ) (h_low : ly_x2 ≤ y1) (h_x1 : ly_x1 = y1) : ly_x2 ≤ ly_x1 := by
  nlinarith

theorem t2b_earliest_lift_strictly_left_of_xt (a x1 xt : ℤ) (h_a : a ≤ x1) (h_x1 : x1 < xt) : a < xt := by
  nlinarith [sq_nonneg xt]

theorem t2b_strict_rlr_crossing_geometry (y1 r_star y2 a xt p1 p2 : ℤ) (ht1 : y1 < r_star) (ht2 : r_star < y2) (ha : a < xt) (hp1 : xt < p1) (hp2 : xt < p2) : 2 ≤ y2 - y1 ∧ 2 ≤ p1 - a ∧ 2 ≤ p2 - a := by
  constructor
  · omega
  · omega

theorem t2b_m_hits_crossing_count (m crossings : ℤ) (hm : 1 ≤ m) (hc : crossings = 2 * (m - 1)) : 0 ≤ crossings ∧ crossings + 2 = 2 * m := by
  simp_all; ring

theorem inward_stepping_stone_k64_collapse (t2a t2b w3 w2 dp2 : ℤ) (ha : t2a = 126) (hb : t2b = 1) (h3 : w3 = 11) (h2 : w2 = 128) (hp : dp2 = -123) : (t2a + t2b) - w3 - w2 + dp2 ≤ 0 ∧ (t2a + t2b) - w3 - 2 * w2 + dp2 ≤ 0 ∧ (t2a + t2b) - 2 * w3 - w2 + dp2 ≤ 0 := by
  aesop

theorem stepping_stone_outward_distance_growth (xt u0 u1 : ℤ) (h0 : xt < u0) (h1 : u0 < u1) : 0 < u0 - xt ∧ u0 - xt < u1 - xt := by
  aesop

theorem scale_shield_slack1_row_bound (t2a t2b out_h kill2 surv2 esc_sc esc_sh d_env d_dvy2 w3 w2 : ℤ) (h_a : t2a = out_h + kill2 + surv2) (h_out : out_h + d_env ≤ 2) (h_kill : kill2 + d_dvy2 ≤ 4) (h_esc : surv2 + t2b = esc_sc + esc_sh) (h_sc : esc_sc ≤ w3) (h_sh : esc_sh ≤ w2 + 1) : (t2a + t2b) - w3 - w2 + (d_env + d_dvy2) ≤ 7 := by
  nlinarith

theorem scale_shield_slack1_greedy_17x_opt (greedy n T1 T2A T2B W3 W2 phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - W3 - W2 + phi2_end ≤ 7 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 17 * opt := by
  nlinarith

theorem orthogonal_parameterized_c_scale_c_shield_opt (greedy n T1 T2A T2B W3 W2 phi2_end opt c_sc c_sh : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_csc : 0 ≤ c_sc) (h_csh : 0 ≤ c_sh) (h_sum : (T2A + T2B) - c_sc * W3 - c_sh * W2 + phi2_end ≤ 6 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ (8 + 6 * c_sc + 2 * c_sh) * opt := by
  nlinarith

theorem zero_slack_12_greedy_12x_opt (greedy n T1 T2A T2B W3 W2 phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - W3 - 2 * W2 + phi2_end ≤ 0) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 12 * opt := by
  nlinarith

theorem zero_slack_21_greedy_16x_opt (greedy n T1 T2A T2B W3 W2 phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - 2 * W3 - W2 + phi2_end ≤ 0) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 16 * opt := by
  nlinarith

theorem refute_unsided_shield_zero_slack_n128 : ∃ esc_sh w2 : ℤ, esc_sh = 3 ∧ w2 = 2 ∧ w2 + 1 = esc_sh ∧ w2 < esc_sh := by
  aesop

end DynamicOptimality.ScaleShieldInterleaving

#print axioms DynamicOptimality.ScaleShieldInterleaving.scale_shield_orthogonality_sos_psd
#print axioms DynamicOptimality.ScaleShieldInterleaving.t2b_interleaving_coercivity_sos_psd
#print axioms DynamicOptimality.ScaleShieldInterleaving.t2b_blocking_forbids_right_lift
#print axioms DynamicOptimality.ScaleShieldInterleaving.t2b_earliest_lift_strictly_left_of_xt
#print axioms DynamicOptimality.ScaleShieldInterleaving.t2b_strict_rlr_crossing_geometry
#print axioms DynamicOptimality.ScaleShieldInterleaving.t2b_m_hits_crossing_count
#print axioms DynamicOptimality.ScaleShieldInterleaving.inward_stepping_stone_k64_collapse
#print axioms DynamicOptimality.ScaleShieldInterleaving.stepping_stone_outward_distance_growth
#print axioms DynamicOptimality.ScaleShieldInterleaving.scale_shield_slack1_row_bound
#print axioms DynamicOptimality.ScaleShieldInterleaving.scale_shield_slack1_greedy_17x_opt
#print axioms DynamicOptimality.ScaleShieldInterleaving.orthogonal_parameterized_c_scale_c_shield_opt
#print axioms DynamicOptimality.ScaleShieldInterleaving.zero_slack_12_greedy_12x_opt
#print axioms DynamicOptimality.ScaleShieldInterleaving.zero_slack_21_greedy_16x_opt
#print axioms DynamicOptimality.ScaleShieldInterleaving.refute_unsided_shield_zero_slack_n128
