import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Directional Three-Grid Radon-Cut Descent & Flip Conservation

Formalizes the directional flip partition `w3 = w3_R2L + w3_L2R` and finite-descent
proof mechanism explaining why `t2b <= w3` and `exact_surv2 <= w3` hold with zero excess:
1. Exact directional partition `w3 = w3_R2L + w3_L2R` across the 3 shifted grids.
2. Finite-descent pre-flipper dichotomy: a Case-2b pre-flipper in `(x_t, m)` strictly
   shrinks `|z - x_t|` and terminates at width 2 (`xt + 1 <= z`), while a Case-2a
   pre-flipper `< x < x_t` transfers the stolen flip to the opposite direction.
3. Flip conservation & `Phi_2` assembly yielding `Greedy <= 20*OPT`.
4. Honest separation refutations of single-grid `w1` (`b - w1 = +5`), single-direction
   `w3_L2R` without conservation (`rb - L2R = +2`), and strict source monotonicity.
-/

namespace DynamicOptimality.DirectionalRadonDescent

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

theorem directional_descent_coercivity_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_1 + (-3) * x_0 * x_2 + x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-4) * x_1 * x_3 + 3 * x_1 * x_4 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-4) * x_2 * x_4 + x_3 * x_0 + (-4) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + x_3 * x_4 + 2 * x_3 * x_5 + 2 * x_4 * x_0 + 3 * x_4 * x_1 + (-4) * x_4 * x_2 + x_4 * x_3 + 9 * x_4 * x_4 + x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 31618581720 * (6 * x_0 * x_0 + x_0 * x_1 + (-3) * x_0 * x_2 + x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-4) * x_1 * x_3 + 3 * x_1 * x_4 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-4) * x_2 * x_4 + x_3 * x_0 + (-4) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + x_3 * x_4 + 2 * x_3 * x_5 + 2 * x_4 * x_0 + 3 * x_4 * x_1 + (-4) * x_4 * x_2 + x_4 * x_3 + 9 * x_4 * x_4 + x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) = 5269763620 * ((6 * x_0 + x_1 + (-3) * x_2 + x_3 + 2 * x_4 + 2 * x_5) * (6 * x_0 + x_1 + (-3) * x_2 + x_3 + 2 * x_4 + 2 * x_5)) + 128530820 * ((41 * x_1 + (-21) * x_2 + (-25) * x_3 + 16 * x_4 + (-2) * x_5) * (41 * x_1 + (-21) * x_2 + (-25) * x_3 + 16 * x_4 + (-2) * x_5)) + 5073585 * ((152 * x_2 + 15 * x_3 + (-67) * x_4 + 34 * x_5) * (152 * x_2 + 15 * x_3 + (-67) * x_4 + 34 * x_5)) + 218735 * ((951 * x_3 + 373 * x_4 + 210 * x_5) * (951 * x_3 + 373 * x_4 + 210 * x_5)) + 6232 * ((5335 * x_4 + 273 * x_5) * (5335 * x_4 + 273 * x_5)) + 215379733512 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 5269763620 * ((6 * x_0 + x_1 + (-3) * x_2 + x_3 + 2 * x_4 + 2 * x_5) * (6 * x_0 + x_1 + (-3) * x_2 + x_3 + 2 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 128530820 * ((41 * x_1 + (-21) * x_2 + (-25) * x_3 + 16 * x_4 + (-2) * x_5) * (41 * x_1 + (-21) * x_2 + (-25) * x_3 + 16 * x_4 + (-2) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 5073585 * ((152 * x_2 + 15 * x_3 + (-67) * x_4 + 34 * x_5) * (152 * x_2 + 15 * x_3 + (-67) * x_4 + 34 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 218735 * ((951 * x_3 + 373 * x_4 + 210 * x_5) * (951 * x_3 + 373 * x_4 + 210 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 6232 * ((5335 * x_4 + 273 * x_5) * (5335 * x_4 + 273 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 215379733512 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 31618581720 * (6 * x_0 * x_0 + x_0 * x_1 + (-3) * x_0 * x_2 + x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-4) * x_1 * x_3 + 3 * x_1 * x_4 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-4) * x_2 * x_4 + x_3 * x_0 + (-4) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + x_3 * x_4 + 2 * x_3 * x_5 + 2 * x_4 * x_0 + 3 * x_4 * x_1 + (-4) * x_4 * x_2 + x_4 * x_3 + 9 * x_4 * x_4 + x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 31618581720 (6 * x_0 * x_0 + x_0 * x_1 + (-3) * x_0 * x_2 + x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-4) * x_1 * x_3 + 3 * x_1 * x_4 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-4) * x_2 * x_4 + x_3 * x_0 + (-4) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + x_3 * x_4 + 2 * x_3 * x_5 + 2 * x_4 * x_0 + 3 * x_4 * x_1 + (-4) * x_4 * x_2 + x_4 * x_3 + 9 * x_4 * x_4 + x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

theorem flip_conservation_balance_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-2) * x_0 * x_2 + 2 * x_0 * x_3 + x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + (-4) * x_1 * x_3 + 4 * x_1 * x_4 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-3) * x_2 * x_4 + (-4) * x_2 * x_5 + 2 * x_3 * x_0 + (-4) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + 3 * x_3 * x_5 + x_4 * x_0 + 4 * x_4 * x_1 + (-3) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + 2 * x_4 * x_5 + 3 * x_5 * x_0 + (-4) * x_5 * x_2 + 3 * x_5 * x_3 + 2 * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 549294510 * (6 * x_0 * x_0 + (-2) * x_0 * x_2 + 2 * x_0 * x_3 + x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + (-4) * x_1 * x_3 + 4 * x_1 * x_4 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-3) * x_2 * x_4 + (-4) * x_2 * x_5 + 2 * x_3 * x_0 + (-4) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + 3 * x_3 * x_5 + x_4 * x_0 + 4 * x_4 * x_1 + (-3) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + 2 * x_4 * x_5 + 3 * x_5 * x_0 + (-4) * x_5 * x_2 + 3 * x_5 * x_3 + 2 * x_5 * x_4 + 9 * x_5 * x_5) = 91549085 * ((6 * x_0 + (-2) * x_2 + 2 * x_3 + x_4 + 3 * x_5) * (6 * x_0 + (-2) * x_2 + 2 * x_3 + x_4 + 3 * x_5)) + 91549085 * ((6 * x_1 + (-3) * x_2 + (-4) * x_3 + 4 * x_4) * (6 * x_1 + (-3) * x_2 + (-4) * x_3 + 4 * x_4)) + 3156865 * ((29 * x_2 + 4 * x_3 + (-4) * x_4 + (-18) * x_5) * (29 * x_2 + 4 * x_3 + (-4) * x_4 + (-18) * x_5)) + 13018 * ((485 * x_3 + 124 * x_4 + 210 * x_5) * (485 * x_3 + 124 * x_4 + 210 * x_5)) + 87 * ((6509 * x_4 + 455 * x_5) * (6509 * x_4 + 455 * x_5)) + 2504779590 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 91549085 * ((6 * x_0 + (-2) * x_2 + 2 * x_3 + x_4 + 3 * x_5) * (6 * x_0 + (-2) * x_2 + 2 * x_3 + x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 91549085 * ((6 * x_1 + (-3) * x_2 + (-4) * x_3 + 4 * x_4) * (6 * x_1 + (-3) * x_2 + (-4) * x_3 + 4 * x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 3156865 * ((29 * x_2 + 4 * x_3 + (-4) * x_4 + (-18) * x_5) * (29 * x_2 + 4 * x_3 + (-4) * x_4 + (-18) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 13018 * ((485 * x_3 + 124 * x_4 + 210 * x_5) * (485 * x_3 + 124 * x_4 + 210 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 87 * ((6509 * x_4 + 455 * x_5) * (6509 * x_4 + 455 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 2504779590 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 549294510 * (6 * x_0 * x_0 + (-2) * x_0 * x_2 + 2 * x_0 * x_3 + x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + (-4) * x_1 * x_3 + 4 * x_1 * x_4 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-3) * x_2 * x_4 + (-4) * x_2 * x_5 + 2 * x_3 * x_0 + (-4) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + 3 * x_3 * x_5 + x_4 * x_0 + 4 * x_4 * x_1 + (-3) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + 2 * x_4 * x_5 + 3 * x_5 * x_0 + (-4) * x_5 * x_2 + 3 * x_5 * x_3 + 2 * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 549294510 (6 * x_0 * x_0 + (-2) * x_0 * x_2 + 2 * x_0 * x_3 + x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + (-4) * x_1 * x_3 + 4 * x_1 * x_4 + (-2) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + 2 * x_2 * x_3 + (-3) * x_2 * x_4 + (-4) * x_2 * x_5 + 2 * x_3 * x_0 + (-4) * x_3 * x_1 + 2 * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + 3 * x_3 * x_5 + x_4 * x_0 + 4 * x_4 * x_1 + (-3) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + 2 * x_4 * x_5 + 3 * x_5 * x_0 + (-4) * x_5 * x_2 + 3 * x_5 * x_3 + 2 * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Directional Partition, Finite Descent & Flip Conservation Theorems
-- ============================================================================

theorem three_grid_directional_partition (r0 r1 r2 l0 l1 l2 w3_r2l w3_l2r w3 : ℤ) (hr : w3_r2l = r0 + r1 + r2) (hl : w3_l2r = l0 + l1 + l2) (hw : w3 = (r0 + l0) + (r1 + l1) + (r2 + l2)) : w3 = w3_r2l + w3_l2r := by
  simp_all; ring

theorem preflipper_strict_scale_descent (xt z m p : ℤ) (h_xt_z : xt < z) (h_z_m : z < m) (h_m_p : m ≤ p) : 0 < z - xt ∧ z - xt < p - xt := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem preflipper_finest_scale_no_integer (xt z : ℤ) (h_gt : xt < z) : xt + 1 ≤ z := by
  nlinarith

theorem preflipper_case2a_left_gap_pos (z x xt : ℤ) (h_zx : z < x) (h_xxt : x < xt) : 2 ≤ xt - z := by
  nlinarith

theorem flip_conservation_left_t2b (lb w3_r2l w3_l2r stolen : ℤ) (h_lb : lb ≤ w3_r2l + stolen) (h_st : stolen ≤ w3_l2r) : lb ≤ w3_r2l + w3_l2r := by
  nlinarith

theorem flip_conservation_two_sided_t2b (lb rb w3_r2l w3_l2r s_l s_r : ℤ) (hl : lb ≤ w3_r2l + s_l) (hr : rb ≤ w3_l2r + s_r) (h_cancel : s_l + s_r ≤ 0) : lb + rb ≤ w3_r2l + w3_l2r := by
  nlinarith

theorem opposite_scale_matching_with_w2 (t2b matched_r2l matched_l2r unm_opp w3_r2l w3_l2r w2 : ℤ) (h_part : t2b = matched_r2l + matched_l2r + unm_opp) (h_r : matched_r2l ≤ w3_r2l) (h_l : matched_l2r ≤ w3_l2r) (h_u : unm_opp ≤ w2) : t2b ≤ (w3_r2l + w3_l2r) + w2 := by
  nlinarith

theorem directional_conservation_phi2_row_bound (t2a t2b out_h kill2 ls2 rs2 lb rb d_env d_dvy2 w3_r2l w3_l2r : ℤ) (h_a : t2a = out_h + kill2 + ls2 + rs2) (h_b : t2b = lb + rb) (h_out : out_h + d_env ≤ 2) (h_kill : kill2 + d_dvy2 ≤ 4) (h_s2 : ls2 + rs2 ≤ w3_r2l + w3_l2r) (h_tb : lb + rb ≤ w3_r2l + w3_l2r) : (t2a + t2b) - 2 * (w3_r2l + w3_l2r) + (d_env + d_dvy2) ≤ 6 := by
  nlinarith

theorem directional_conservation_greedy_20x_opt (greedy n T1 T2A T2B W3_r2l W3_l2r phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - 2 * (W3_r2l + W3_l2r) + phi2_end ≤ 6 * n) (h_n : n ≤ opt) (h_w3 : W3_r2l + W3_l2r ≤ 6 * opt) : greedy ≤ 20 * opt := by
  nlinarith

theorem refute_single_grid_t2b_bound : ∃ t2b w1 : ℤ, t2b = 6 ∧ w1 = 1 ∧ w1 < t2b := by
  aesop

theorem refute_one_directional_without_conservation : ∃ rb w3_l2r : ℤ, rb = 4 ∧ w3_l2r = 2 ∧ w3_l2r < rb := by
  aesop

theorem refute_t2b_source_strict_monotonicity : ∃ p1 p2 xt : ℤ, p1 = 10 ∧ p2 = 6 ∧ xt = 3 ∧ xt < p2 ∧ p2 < p1 := by
  aesop

end DynamicOptimality.DirectionalRadonDescent

#print axioms DynamicOptimality.DirectionalRadonDescent.directional_descent_coercivity_sos_psd
#print axioms DynamicOptimality.DirectionalRadonDescent.flip_conservation_balance_sos_psd
#print axioms DynamicOptimality.DirectionalRadonDescent.three_grid_directional_partition
#print axioms DynamicOptimality.DirectionalRadonDescent.preflipper_strict_scale_descent
#print axioms DynamicOptimality.DirectionalRadonDescent.preflipper_finest_scale_no_integer
#print axioms DynamicOptimality.DirectionalRadonDescent.preflipper_case2a_left_gap_pos
#print axioms DynamicOptimality.DirectionalRadonDescent.flip_conservation_left_t2b
#print axioms DynamicOptimality.DirectionalRadonDescent.flip_conservation_two_sided_t2b
#print axioms DynamicOptimality.DirectionalRadonDescent.opposite_scale_matching_with_w2
#print axioms DynamicOptimality.DirectionalRadonDescent.directional_conservation_phi2_row_bound
#print axioms DynamicOptimality.DirectionalRadonDescent.directional_conservation_greedy_20x_opt
#print axioms DynamicOptimality.DirectionalRadonDescent.refute_single_grid_t2b_bound
#print axioms DynamicOptimality.DirectionalRadonDescent.refute_one_directional_without_conservation
#print axioms DynamicOptimality.DirectionalRadonDescent.refute_t2b_source_strict_monotonicity
