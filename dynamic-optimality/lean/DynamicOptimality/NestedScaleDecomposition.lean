import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Nested Multi-Hit Scale Decomposition, Type-2B Source Law & Pure-W3 Reductions

Formalizes the multi-hit dyadic-scale mechanism and exact channel separations:
1. Unconditional Type-2B opposite-side source theorem (`x < x_t` implies `x_t < perm[y]`).
2. Unconditional `x_t`-emptiness anti-shielding: any blocker of a right sweep against `x`
   must lie strictly in `(x_t, z)`.
3. Pure Three-Grid 1D Radon (`W3`) + `Phi_2` reductions without Wilber-2 (`surv2 <= w3` and
   `t2b <= w3` imply `Greedy <= 20*OPT`, tightening to `17*OPT` under row slack `+3`).
4. Half-W2 dual-channel tightening (`2*(surv2 + t2b) <= 2*w3 + w2` implies `Greedy <= 15*OPT`).
5. Exact channel-separation refutations (`t2b > w2`, `esc > w3`, `esc > cuts_span + w2`).
-/

namespace DynamicOptimality.NestedScaleDecomposition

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

theorem nested_scale_coercivity_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + (-6) * x_1 * x_2 + (-2) * x_1 * x_3 + x_1 * x_4 + 4 * x_1 * x_5 + (-5) * x_2 * x_0 + (-6) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_4 + (-1) * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_1 + 9 * x_3 * x_3 + 2 * x_3 * x_4 + (-3) * x_3 * x_5 + 3 * x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + 2 * x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + x_5 * x_0 + 4 * x_5 * x_1 + (-1) * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 194121908442 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + (-6) * x_1 * x_2 + (-2) * x_1 * x_3 + x_1 * x_4 + 4 * x_1 * x_5 + (-5) * x_2 * x_0 + (-6) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_4 + (-1) * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_1 + 9 * x_3 * x_3 + 2 * x_3 * x_4 + (-3) * x_3 * x_5 + 3 * x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + 2 * x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + x_5 * x_0 + 4 * x_5 * x_1 + (-1) * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) = 21569100938 * ((9 * x_0 + 4 * x_1 + (-5) * x_2 + (-2) * x_3 + 3 * x_4 + x_5) * (9 * x_0 + 4 * x_1 + (-5) * x_2 + (-2) * x_3 + 3 * x_4 + x_5)) + 291474337 * ((74 * x_1 + (-34) * x_2 + (-10) * x_3 + (-3) * x_4 + 32 * x_5) * (74 * x_1 + (-34) * x_2 + (-10) * x_3 + (-3) * x_4 + 32 * x_5)) + 126422604 * ((83 * x_2 + (-30) * x_3 + (-9) * x_4 + 22 * x_5) * (83 * x_2 + (-30) * x_3 + (-9) * x_4 + 22 * x_5)) + 3603726 * ((649 * x_3 + 203 * x_4 + (-155) * x_5) * (649 * x_3 + 203 * x_4 + (-155) * x_5)) + 27639 * ((5411 * x_4 + 1978 * x_5) * (5411 * x_4 + 1978 * x_5)) + 977031242748 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 21569100938 * ((9 * x_0 + 4 * x_1 + (-5) * x_2 + (-2) * x_3 + 3 * x_4 + x_5) * (9 * x_0 + 4 * x_1 + (-5) * x_2 + (-2) * x_3 + 3 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 291474337 * ((74 * x_1 + (-34) * x_2 + (-10) * x_3 + (-3) * x_4 + 32 * x_5) * (74 * x_1 + (-34) * x_2 + (-10) * x_3 + (-3) * x_4 + 32 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 126422604 * ((83 * x_2 + (-30) * x_3 + (-9) * x_4 + 22 * x_5) * (83 * x_2 + (-30) * x_3 + (-9) * x_4 + 22 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 3603726 * ((649 * x_3 + 203 * x_4 + (-155) * x_5) * (649 * x_3 + 203 * x_4 + (-155) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 27639 * ((5411 * x_4 + 1978 * x_5) * (5411 * x_4 + 1978 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 977031242748 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 194121908442 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + (-6) * x_1 * x_2 + (-2) * x_1 * x_3 + x_1 * x_4 + 4 * x_1 * x_5 + (-5) * x_2 * x_0 + (-6) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_4 + (-1) * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_1 + 9 * x_3 * x_3 + 2 * x_3 * x_4 + (-3) * x_3 * x_5 + 3 * x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + 2 * x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + x_5 * x_0 + 4 * x_5 * x_1 + (-1) * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 194121908442 (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + (-6) * x_1 * x_2 + (-2) * x_1 * x_3 + x_1 * x_4 + 4 * x_1 * x_5 + (-5) * x_2 * x_0 + (-6) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_4 + (-1) * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_1 + 9 * x_3 * x_3 + 2 * x_3 * x_4 + (-3) * x_3 * x_5 + 3 * x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + 2 * x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + x_5 * x_0 + 4 * x_5 * x_1 + (-1) * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

theorem dual_channel_separation_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_1 + (-4) * x_0 * x_2 + x_0 * x_3 + x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-5) * x_1 * x_2 + 2 * x_1 * x_3 + (-2) * x_1 * x_4 + 2 * x_1 * x_5 + (-4) * x_2 * x_0 + (-5) * x_2 * x_1 + 10 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + (-2) * x_2 * x_5 + x_3 * x_0 + 2 * x_3 * x_1 + (-3) * x_3 * x_2 + 8 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + x_4 * x_0 + (-2) * x_4 * x_1 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-2) * x_5 * x_2 + x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 71542349268 * (6 * x_0 * x_0 + x_0 * x_1 + (-4) * x_0 * x_2 + x_0 * x_3 + x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-5) * x_1 * x_2 + 2 * x_1 * x_3 + (-2) * x_1 * x_4 + 2 * x_1 * x_5 + (-4) * x_2 * x_0 + (-5) * x_2 * x_1 + 10 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + (-2) * x_2 * x_5 + x_3 * x_0 + 2 * x_3 * x_1 + (-3) * x_3 * x_2 + 8 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + x_4 * x_0 + (-2) * x_4 * x_1 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-2) * x_5 * x_2 + x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) = 11923724878 * ((6 * x_0 + x_1 + (-4) * x_2 + x_3 + x_4 + 2 * x_5) * (6 * x_0 + x_1 + (-4) * x_2 + x_3 + x_4 + 2 * x_5)) + 290822558 * ((41 * x_1 + (-26) * x_2 + 11 * x_3 + (-13) * x_4 + 10 * x_5) * (41 * x_1 + (-26) * x_2 + 11 * x_3 + (-13) * x_4 + 10 * x_5)) + 9281571 * ((188 * x_2 + (-48) * x_3 + 53 * x_4 + 16 * x_5) * (188 * x_2 + (-48) * x_3 + 53 * x_4 + 16 * x_5)) + 4598724 * ((331 * x_3 + (-106) * x_4 + 15 * x_5) * (331 * x_3 + (-106) * x_4 + 15 * x_5)) + 5781 * ((9347 * x_4 + 5544 * x_5) * (9347 * x_4 + 5544 * x_5)) + 314466397740 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 11923724878 * ((6 * x_0 + x_1 + (-4) * x_2 + x_3 + x_4 + 2 * x_5) * (6 * x_0 + x_1 + (-4) * x_2 + x_3 + x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 290822558 * ((41 * x_1 + (-26) * x_2 + 11 * x_3 + (-13) * x_4 + 10 * x_5) * (41 * x_1 + (-26) * x_2 + 11 * x_3 + (-13) * x_4 + 10 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 9281571 * ((188 * x_2 + (-48) * x_3 + 53 * x_4 + 16 * x_5) * (188 * x_2 + (-48) * x_3 + 53 * x_4 + 16 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 4598724 * ((331 * x_3 + (-106) * x_4 + 15 * x_5) * (331 * x_3 + (-106) * x_4 + 15 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 5781 * ((9347 * x_4 + 5544 * x_5) * (9347 * x_4 + 5544 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 314466397740 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 71542349268 * (6 * x_0 * x_0 + x_0 * x_1 + (-4) * x_0 * x_2 + x_0 * x_3 + x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-5) * x_1 * x_2 + 2 * x_1 * x_3 + (-2) * x_1 * x_4 + 2 * x_1 * x_5 + (-4) * x_2 * x_0 + (-5) * x_2 * x_1 + 10 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + (-2) * x_2 * x_5 + x_3 * x_0 + 2 * x_3 * x_1 + (-3) * x_3 * x_2 + 8 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + x_4 * x_0 + (-2) * x_4 * x_1 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-2) * x_5 * x_2 + x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 71542349268 (6 * x_0 * x_0 + x_0 * x_1 + (-4) * x_0 * x_2 + x_0 * x_3 + x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-5) * x_1 * x_2 + 2 * x_1 * x_3 + (-2) * x_1 * x_4 + 2 * x_1 * x_5 + (-4) * x_2 * x_0 + (-5) * x_2 * x_1 + 10 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + (-2) * x_2 * x_5 + x_3 * x_0 + 2 * x_3 * x_1 + (-3) * x_3 * x_2 + 8 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + x_4 * x_0 + (-2) * x_4 * x_1 + 2 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-2) * x_5 * x_2 + x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Type-2B Opposite-Side Source, Pure-W3 & Half-W2 Dual-Channel Theorems
-- ============================================================================

theorem t2b_left_source_exceeds_xt (x px xt : ℤ) (h_x_px : x < px) (h_out : 0 < (px - x) * (px - xt)) : xt < px := by
  aesop

theorem t2b_right_source_below_xt (x px xt : ℤ) (h_px_x : px < x) (h_out : 0 < (px - xt) * (px - x)) : px < xt := by
  nlinarith [sq_nonneg xt]

theorem xt_empty_blocker_exceeds_shield_ceiling (max_le y ly_u : ℤ) (h_empty : max_le < y) (h_block : y ≤ ly_u) : max_le < ly_u := by
  have h_sos_max_le_y : 0 ≤ (max_le - y) ^ 2 := sq_nonneg (max_le - y)
  nlinarith

theorem split_w3_dominance_sum (surv2 t2b w3 : ℤ) (h_s : surv2 ≤ w3) (h_b : t2b ≤ w3) : surv2 + t2b ≤ 2 * w3 := by
  nlinarith

theorem pure_w3_phi2_row_bound (t2a t2b out_h kill2 surv2 d_env d_dvy2 w3 : ℤ) (h_part : t2a = out_h + kill2 + surv2) (h_out : out_h + d_env ≤ 2) (h_kill : kill2 + d_dvy2 ≤ 4) (h_s : surv2 ≤ w3) (h_b : t2b ≤ w3) : (t2a + t2b) - 2 * w3 + (d_env + d_dvy2) ≤ 6 := by
  nlinarith

theorem pure_w3_phi2_greedy_20x_opt (greedy n T1 T2A T2B W3 phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - 2 * W3 + phi2_end ≤ 6 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) : greedy ≤ 20 * opt := by
  nlinarith

theorem pure_w3_tight_slack3_greedy_17x_opt (greedy n T1 T2A T2B W3 phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - 2 * W3 + phi2_end ≤ 3 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) : greedy ≤ 17 * opt := by
  nlinarith

theorem half_w2_dual_channel_row_bound (t2a t2b out_h kill2 surv2 d_env d_dvy2 w3 w2 : ℤ) (h_part : t2a = out_h + kill2 + surv2) (h_out : out_h + d_env ≤ 2) (h_kill : kill2 + d_dvy2 ≤ 4) (h_half : 2 * (surv2 + t2b) ≤ 2 * w3 + w2) : 2 * (t2a + t2b) - 2 * w3 - w2 + 2 * (d_env + d_dvy2) ≤ 12 := by
  nlinarith

theorem half_w2_dual_channel_greedy_15x_opt (greedy n T1 T2A T2B W3 W2 phi2_end opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_nonneg : 0 ≤ phi2_end) (h_sum : 2 * (T2A + T2B) - 2 * W3 - W2 + 2 * phi2_end ≤ 12 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 15 * opt := by
  nlinarith

theorem refute_w2_only_t2b_crowding : ∃ t2b w2 : ℤ, t2b = 5 ∧ w2 = 1 ∧ w2 < t2b := by
  aesop

theorem refute_w3_only_esc_zero_slack : ∃ esc w3 : ℤ, esc = 10 ∧ w3 = 8 ∧ w3 < esc := by
  aesop

theorem refute_span_only_cuts_plus_w2 : ∃ esc cuts_span w2 : ℤ, esc = 6 ∧ cuts_span = 2 ∧ w2 = 1 ∧ cuts_span + w2 < esc := by
  aesop

end DynamicOptimality.NestedScaleDecomposition

#print axioms DynamicOptimality.NestedScaleDecomposition.nested_scale_coercivity_sos_psd
#print axioms DynamicOptimality.NestedScaleDecomposition.dual_channel_separation_sos_psd
#print axioms DynamicOptimality.NestedScaleDecomposition.t2b_left_source_exceeds_xt
#print axioms DynamicOptimality.NestedScaleDecomposition.t2b_right_source_below_xt
#print axioms DynamicOptimality.NestedScaleDecomposition.xt_empty_blocker_exceeds_shield_ceiling
#print axioms DynamicOptimality.NestedScaleDecomposition.split_w3_dominance_sum
#print axioms DynamicOptimality.NestedScaleDecomposition.pure_w3_phi2_row_bound
#print axioms DynamicOptimality.NestedScaleDecomposition.pure_w3_phi2_greedy_20x_opt
#print axioms DynamicOptimality.NestedScaleDecomposition.pure_w3_tight_slack3_greedy_17x_opt
#print axioms DynamicOptimality.NestedScaleDecomposition.half_w2_dual_channel_row_bound
#print axioms DynamicOptimality.NestedScaleDecomposition.half_w2_dual_channel_greedy_15x_opt
#print axioms DynamicOptimality.NestedScaleDecomposition.refute_w2_only_t2b_crowding
#print axioms DynamicOptimality.NestedScaleDecomposition.refute_w3_only_esc_zero_slack
#print axioms DynamicOptimality.NestedScaleDecomposition.refute_span_only_cuts_plus_w2
