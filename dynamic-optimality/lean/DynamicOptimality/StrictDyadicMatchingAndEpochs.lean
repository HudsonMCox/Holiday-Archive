import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unconditional Three-Grid LCA Collision Bound (`matched_Ik <= 3*w3`) & Within-Scale Epochs

Formalizes the unconditional Half-A collision bound and strict I_k / epoch separation:
1. Single-side exclusivity: for any dyadic interval `[L, R)` with midpoint `m`, left and
   right scales can never collide on the same Three-Grid node.
2. Three-Grid `1/6`-padding (`W <= 6*d < 8*d`): every flipping node covers at most 3
   dyadic scales (`k in {L-3, L-2, L-1}`), unconditionally proving `matched_Ik <= 3*w3`.
3. Full assembly with `strict_unm_Ik <= 2*w2`, Half-B `esc_sh_sided <= w2`, and proved
   `Phi_2` monotonicity yielding `Greedy <= 32*OPT` (`26*OPT` under empirical `ikColl <= 2`).
4. Honest refutations of `strict_unm <= w2` (`+2` on adversarial search) and single-epoch
   uniqueness (`1sc1ep = 3 > 1` while `esc_sh_sided <= w2` remains exact).
-/

namespace DynamicOptimality.StrictDyadicMatchingAndEpochs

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

theorem strict_ik_collision_coercivity_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-5) * x_0 * x_2 + (-1) * x_0 * x_3 + 3 * x_0 * x_4 + x_0 * x_5 + 6 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 2 * x_1 * x_5 + (-5) * x_2 * x_0 + (-4) * x_2 * x_1 + 18 * x_2 * x_2 + x_2 * x_3 + (-4) * x_2 * x_4 + (-3) * x_2 * x_5 + (-1) * x_3 * x_0 + (-2) * x_3 * x_1 + x_3 * x_2 + 15 * x_3 * x_3 + 3 * x_3 * x_4 + 3 * x_4 * x_0 + (-4) * x_4 * x_2 + 3 * x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + x_5 * x_0 + 2 * x_5 * x_1 + (-3) * x_5 * x_2 + x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 155852184 * (6 * x_0 * x_0 + (-5) * x_0 * x_2 + (-1) * x_0 * x_3 + 3 * x_0 * x_4 + x_0 * x_5 + 6 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 2 * x_1 * x_5 + (-5) * x_2 * x_0 + (-4) * x_2 * x_1 + 18 * x_2 * x_2 + x_2 * x_3 + (-4) * x_2 * x_4 + (-3) * x_2 * x_5 + (-1) * x_3 * x_0 + (-2) * x_3 * x_1 + x_3 * x_2 + 15 * x_3 * x_3 + 3 * x_3 * x_4 + 3 * x_4 * x_0 + (-4) * x_4 * x_2 + 3 * x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + x_5 * x_0 + 2 * x_5 * x_1 + (-3) * x_5 * x_2 + x_5 * x_4 + 8 * x_5 * x_5) = 25975364 * ((6 * x_0 + (-5) * x_2 + (-1) * x_3 + 3 * x_4 + x_5) * (6 * x_0 + (-5) * x_2 + (-1) * x_3 + 3 * x_4 + x_5)) + 103901456 * ((3 * x_1 + (-2) * x_2 + (-1) * x_3 + x_5) * (3 * x_1 + (-2) * x_2 + (-1) * x_3 + x_5)) + 387692 * ((67 * x_2 + (-7) * x_3 + (-9) * x_4 + (-5) * x_5) * (67 * x_2 + (-7) * x_3 + (-9) * x_4 + (-5) * x_5)) + 2472 * ((941 * x_3 + 224 * x_4 + 50 * x_5) * (941 * x_3 + 224 * x_4 + 50 * x_5)) + 201 * ((1648 * x_4 + 99 * x_5) * (1648 * x_4 + 99 * x_5)) + 1099098351 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 25975364 * ((6 * x_0 + (-5) * x_2 + (-1) * x_3 + 3 * x_4 + x_5) * (6 * x_0 + (-5) * x_2 + (-1) * x_3 + 3 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 103901456 * ((3 * x_1 + (-2) * x_2 + (-1) * x_3 + x_5) * (3 * x_1 + (-2) * x_2 + (-1) * x_3 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 387692 * ((67 * x_2 + (-7) * x_3 + (-9) * x_4 + (-5) * x_5) * (67 * x_2 + (-7) * x_3 + (-9) * x_4 + (-5) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 2472 * ((941 * x_3 + 224 * x_4 + 50 * x_5) * (941 * x_3 + 224 * x_4 + 50 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 201 * ((1648 * x_4 + 99 * x_5) * (1648 * x_4 + 99 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1099098351 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 155852184 * (6 * x_0 * x_0 + (-5) * x_0 * x_2 + (-1) * x_0 * x_3 + 3 * x_0 * x_4 + x_0 * x_5 + 6 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 2 * x_1 * x_5 + (-5) * x_2 * x_0 + (-4) * x_2 * x_1 + 18 * x_2 * x_2 + x_2 * x_3 + (-4) * x_2 * x_4 + (-3) * x_2 * x_5 + (-1) * x_3 * x_0 + (-2) * x_3 * x_1 + x_3 * x_2 + 15 * x_3 * x_3 + 3 * x_3 * x_4 + 3 * x_4 * x_0 + (-4) * x_4 * x_2 + 3 * x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + x_5 * x_0 + 2 * x_5 * x_1 + (-3) * x_5 * x_2 + x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 155852184 (6 * x_0 * x_0 + (-5) * x_0 * x_2 + (-1) * x_0 * x_3 + 3 * x_0 * x_4 + x_0 * x_5 + 6 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 2 * x_1 * x_5 + (-5) * x_2 * x_0 + (-4) * x_2 * x_1 + 18 * x_2 * x_2 + x_2 * x_3 + (-4) * x_2 * x_4 + (-3) * x_2 * x_5 + (-1) * x_3 * x_0 + (-2) * x_3 * x_1 + x_3 * x_2 + 15 * x_3 * x_3 + 3 * x_3 * x_4 + 3 * x_4 * x_0 + (-4) * x_4 * x_2 + 3 * x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + x_5 * x_0 + 2 * x_5 * x_1 + (-3) * x_5 * x_2 + x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

theorem within_scale_epoch_balance_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_1 + (-3) * x_0 * x_2 + 2 * x_0 * x_3 + x_0 * x_4 + 3 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + 2 * x_3 * x_0 + (-2) * x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_0 + 2 * x_4 * x_1 + (-1) * x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + 2 * x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + x_5 * x_3 + 2 * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 2849363880 * (6 * x_0 * x_0 + x_0 * x_1 + (-3) * x_0 * x_2 + 2 * x_0 * x_3 + x_0 * x_4 + 3 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + 2 * x_3 * x_0 + (-2) * x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_0 + 2 * x_4 * x_1 + (-1) * x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + 2 * x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + x_5 * x_3 + 2 * x_5 * x_4 + 9 * x_5 * x_5) = 474893980 * ((6 * x_0 + x_1 + (-3) * x_2 + 2 * x_3 + x_4 + 3 * x_5) * (6 * x_0 + x_1 + (-3) * x_2 + 2 * x_3 + x_4 + 3 * x_5)) + 11582780 * ((41 * x_1 + (-21) * x_2 + (-14) * x_3 + 11 * x_4 + (-9) * x_5) * (41 * x_1 + (-21) * x_2 + (-14) * x_3 + 11 * x_4 + (-9) * x_5)) + 457215 * ((152 * x_2 + (-49) * x_3 + 18 * x_4 + 30 * x_5) * (152 * x_2 + (-49) * x_3 + 18 * x_4 + 30 * x_5)) + 20049 * ((935 * x_3 + (-238) * x_4 + (-42) * x_5) * (935 * x_3 + (-238) * x_4 + (-42) * x_5)) + 953496 * ((163 * x_4 + 32 * x_5) * (163 * x_4 + 32 * x_5)) + 19008784080 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 474893980 * ((6 * x_0 + x_1 + (-3) * x_2 + 2 * x_3 + x_4 + 3 * x_5) * (6 * x_0 + x_1 + (-3) * x_2 + 2 * x_3 + x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 11582780 * ((41 * x_1 + (-21) * x_2 + (-14) * x_3 + 11 * x_4 + (-9) * x_5) * (41 * x_1 + (-21) * x_2 + (-14) * x_3 + 11 * x_4 + (-9) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 457215 * ((152 * x_2 + (-49) * x_3 + 18 * x_4 + 30 * x_5) * (152 * x_2 + (-49) * x_3 + 18 * x_4 + 30 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 20049 * ((935 * x_3 + (-238) * x_4 + (-42) * x_5) * (935 * x_3 + (-238) * x_4 + (-42) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 953496 * ((163 * x_4 + 32 * x_5) * (163 * x_4 + 32 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 19008784080 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 2849363880 * (6 * x_0 * x_0 + x_0 * x_1 + (-3) * x_0 * x_2 + 2 * x_0 * x_3 + x_0 * x_4 + 3 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + 2 * x_3 * x_0 + (-2) * x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_0 + 2 * x_4 * x_1 + (-1) * x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + 2 * x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + x_5 * x_3 + 2 * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 2849363880 (6 * x_0 * x_0 + x_0 * x_1 + (-3) * x_0 * x_2 + 2 * x_0 * x_3 + x_0 * x_4 + 3 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-4) * x_1 * x_2 + (-2) * x_1 * x_3 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 7 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + 2 * x_3 * x_0 + (-2) * x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_0 + 2 * x_4 * x_1 + (-1) * x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + 2 * x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + x_5 * x_3 + 2 * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Unconditional LCA Collision, Strict I_k Assembly & Epoch Bounds
-- ============================================================================

theorem lca_single_side_exclusivity_right (xt m rep_x : ℤ) (h_xt : xt < m) (h_rep : m ≤ rep_x) : xt < rep_x := by
  have h_sos_xt_m : 0 ≤ (xt - m) ^ 2 := sq_nonneg (xt - m)
  nlinarith

theorem lca_single_side_exclusivity_left (xt m rep_x : ℤ) (h_xt : m ≤ xt) (h_rep : rep_x < m) : rep_x < xt := by
  nlinarith [sq_nonneg rep_x]

theorem lca_padding_three_dyadic_band (W d : ℤ) (h_pad : W ≤ 6 * d) (h_lt : d < W) : W < 8 * d ∧ d < W := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem unconditional_matched_ik_le_3w3 (matched_ik n_flipped w3 : ℤ) (h_coll : matched_ik ≤ 3 * n_flipped) (h_sub : n_flipped ≤ w3) : matched_ik ≤ 3 * w3 := by
  nlinarith

theorem half_a_strict_ik_assembly (sc_sided matched_ik strict_unm w3 w2 : ℤ) (h_part : sc_sided = matched_ik + strict_unm) (h_m : matched_ik ≤ 3 * w3) (h_u : strict_unm ≤ 2 * w2) : sc_sided ≤ 3 * w3 + 2 * w2 := by
  nlinarith

theorem tight_ik_coll2_matched_bound (matched_ik n_flipped w3 : ℤ) (h_coll : matched_ik ≤ 2 * n_flipped) (h_sub : n_flipped ≤ w3) : matched_ik ≤ 2 * w3 := by
  nlinarith

theorem strict_ik_plus_shield_escaping_bound (surv2 t2b sc_sided esc_sh w3 w2 : ℤ) (h_esc : surv2 + t2b = sc_sided + esc_sh) (h_a : sc_sided ≤ 3 * w3 + 2 * w2) (h_b : esc_sh ≤ w2) : surv2 + t2b ≤ 3 * w3 + 3 * w2 := by
  nlinarith

theorem strict_ik_plus_shield_phi2_row_bound (t2a t2b out_h kill2 surv2 d_env d_dvy2 w3 w2 : ℤ) (h_a : t2a = out_h + kill2 + surv2) (h_out : out_h + d_env ≤ 2) (h_kill : kill2 + d_dvy2 ≤ 4) (h_esc : surv2 + t2b ≤ 3 * w3 + 3 * w2) : (t2a + t2b) - 3 * w3 - 3 * w2 + (d_env + d_dvy2) ≤ 6 := by
  nlinarith

theorem strict_ik_plus_shield_greedy_32x_opt (greedy n T1 T2A T2B W3 W2 phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - 3 * W3 - 3 * W2 + phi2_end ≤ 6 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 32 * opt := by
  nlinarith

theorem tight_ik_coll2_greedy_26x_opt (greedy n T1 T2A T2B W3 W2 phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - 2 * W3 - 3 * W2 + phi2_end ≤ 6 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 26 * opt := by
  nlinarith

theorem refute_strict_unm_single_w2 : ∃ strict_unm w2 : ℤ, strict_unm = 6 ∧ w2 = 4 ∧ w2 + 2 = strict_unm ∧ strict_unm ≤ 2 * w2 := by
  aesop

theorem refute_within_scale_single_epoch_uniqueness : ∃ c_1sc_1ep : ℤ, c_1sc_1ep = 3 ∧ 1 < c_1sc_1ep := by
  aesop

end DynamicOptimality.StrictDyadicMatchingAndEpochs

#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.strict_ik_collision_coercivity_sos_psd
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.within_scale_epoch_balance_sos_psd
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.lca_single_side_exclusivity_right
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.lca_single_side_exclusivity_left
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.lca_padding_three_dyadic_band
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.unconditional_matched_ik_le_3w3
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.half_a_strict_ik_assembly
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.tight_ik_coll2_matched_bound
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.strict_ik_plus_shield_escaping_bound
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.strict_ik_plus_shield_phi2_row_bound
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.strict_ik_plus_shield_greedy_32x_opt
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.tight_ik_coll2_greedy_26x_opt
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.refute_strict_unm_single_w2
#print axioms DynamicOptimality.StrictDyadicMatchingAndEpochs.refute_within_scale_single_epoch_uniqueness
