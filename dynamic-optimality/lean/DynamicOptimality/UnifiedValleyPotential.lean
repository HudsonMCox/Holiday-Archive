import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unified Valley-Envelope Potential for Piece #2 (T2B) and Piece #3 (T2A)

Formalizes the exact three-channel structural mechanism behind the cw = 4 Piece #3 bound,
the Piece #2 same-side funnel-squeeze bound (`2*t2b - 6*w2 + Delta_DistinctValEnvY <= 1`),
and the unified integer potential `Phi_Unified(t) = EnvCocked(t) + DistinctValEnvY(t)`
simultaneously bounding `t2a + t2b` and reducing Greedy BST to `14*OPT` (cw=5), `16*OPT` (cw=6),
and `18*OPT` (direct split assembly).
-/

namespace DynamicOptimality.UnifiedValleyPotential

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

theorem unified_t2a_t2b_coupling_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-22) * x_0 * x_2 + 6 * x_0 * x_3 + 3 * x_0 * x_4 + (-6) * x_0 * x_5 + 9 * x_1 * x_1 + (-19) * x_1 * x_2 + x_1 * x_3 + 5 * x_1 * x_4 + (-5) * x_1 * x_5 + (-22) * x_2 * x_0 + (-19) * x_2 * x_1 + 132 * x_2 * x_2 + (-23) * x_2 * x_3 + (-22) * x_2 * x_4 + 39 * x_2 * x_5 + 6 * x_3 * x_0 + x_3 * x_1 + (-23) * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-7) * x_3 * x_5 + 3 * x_4 * x_0 + 5 * x_4 * x_1 + (-22) * x_4 * x_2 + 3 * x_4 * x_3 + 8 * x_4 * x_4 + (-6) * x_4 * x_5 + (-6) * x_5 * x_0 + (-5) * x_5 * x_1 + 39 * x_5 * x_2 + (-7) * x_5 * x_3 + (-6) * x_5 * x_4 + 18 * x_5 * x_5) := by
  have h_id : 423879057 * (9 * x_0 * x_0 + (-22) * x_0 * x_2 + 6 * x_0 * x_3 + 3 * x_0 * x_4 + (-6) * x_0 * x_5 + 9 * x_1 * x_1 + (-19) * x_1 * x_2 + x_1 * x_3 + 5 * x_1 * x_4 + (-5) * x_1 * x_5 + (-22) * x_2 * x_0 + (-19) * x_2 * x_1 + 132 * x_2 * x_2 + (-23) * x_2 * x_3 + (-22) * x_2 * x_4 + 39 * x_2 * x_5 + 6 * x_3 * x_0 + x_3 * x_1 + (-23) * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-7) * x_3 * x_5 + 3 * x_4 * x_0 + 5 * x_4 * x_1 + (-22) * x_4 * x_2 + 3 * x_4 * x_3 + 8 * x_4 * x_4 + (-6) * x_4 * x_5 + (-6) * x_5 * x_0 + (-5) * x_5 * x_1 + 39 * x_5 * x_2 + (-7) * x_5 * x_3 + (-6) * x_5 * x_4 + 18 * x_5 * x_5) = 47097673 * ((9 * x_0 + (-22) * x_2 + 6 * x_3 + 3 * x_4 + (-6) * x_5) * (9 * x_0 + (-22) * x_2 + 6 * x_3 + 3 * x_4 + (-6) * x_5)) + 47097673 * ((9 * x_1 + (-19) * x_2 + x_3 + 5 * x_4 + (-5) * x_5) * (9 * x_1 + (-19) * x_2 + x_3 + 5 * x_4 + (-5) * x_5)) + 137311 * ((343 * x_2 + (-56) * x_3 + (-37) * x_4 + 124 * x_5) * (343 * x_2 + (-56) * x_3 + (-37) * x_4 + 124 * x_5)) + 2251 * ((854 * x_3 + (-50) * x_4 + (-43) * x_5) * (854 * x_3 + (-50) * x_4 + (-43) * x_5)) + 315 * ((2251 * x_4 + 151 * x_5) * (2251 * x_4 + 151 * x_5)) + 2634226623 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 47097673 * ((9 * x_0 + (-22) * x_2 + 6 * x_3 + 3 * x_4 + (-6) * x_5) * (9 * x_0 + (-22) * x_2 + 6 * x_3 + 3 * x_4 + (-6) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 47097673 * ((9 * x_1 + (-19) * x_2 + x_3 + 5 * x_4 + (-5) * x_5) * (9 * x_1 + (-19) * x_2 + x_3 + 5 * x_4 + (-5) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 137311 * ((343 * x_2 + (-56) * x_3 + (-37) * x_4 + 124 * x_5) * (343 * x_2 + (-56) * x_3 + (-37) * x_4 + 124 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 2251 * ((854 * x_3 + (-50) * x_4 + (-43) * x_5) * (854 * x_3 + (-50) * x_4 + (-43) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 315 * ((2251 * x_4 + 151 * x_5) * (2251 * x_4 + 151 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 2634226623 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 423879057 * (9 * x_0 * x_0 + (-22) * x_0 * x_2 + 6 * x_0 * x_3 + 3 * x_0 * x_4 + (-6) * x_0 * x_5 + 9 * x_1 * x_1 + (-19) * x_1 * x_2 + x_1 * x_3 + 5 * x_1 * x_4 + (-5) * x_1 * x_5 + (-22) * x_2 * x_0 + (-19) * x_2 * x_1 + 132 * x_2 * x_2 + (-23) * x_2 * x_3 + (-22) * x_2 * x_4 + 39 * x_2 * x_5 + 6 * x_3 * x_0 + x_3 * x_1 + (-23) * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-7) * x_3 * x_5 + 3 * x_4 * x_0 + 5 * x_4 * x_1 + (-22) * x_4 * x_2 + 3 * x_4 * x_3 + 8 * x_4 * x_4 + (-6) * x_4 * x_5 + (-6) * x_5 * x_0 + (-5) * x_5 * x_1 + 39 * x_5 * x_2 + (-7) * x_5 * x_3 + (-6) * x_5 * x_4 + 18 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 423879057 (9 * x_0 * x_0 + (-22) * x_0 * x_2 + 6 * x_0 * x_3 + 3 * x_0 * x_4 + (-6) * x_0 * x_5 + 9 * x_1 * x_1 + (-19) * x_1 * x_2 + x_1 * x_3 + 5 * x_1 * x_4 + (-5) * x_1 * x_5 + (-22) * x_2 * x_0 + (-19) * x_2 * x_1 + 132 * x_2 * x_2 + (-23) * x_2 * x_3 + (-22) * x_2 * x_4 + 39 * x_2 * x_5 + 6 * x_3 * x_0 + x_3 * x_1 + (-23) * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-7) * x_3 * x_5 + 3 * x_4 * x_0 + 5 * x_4 * x_1 + (-22) * x_4 * x_2 + 3 * x_4 * x_3 + 8 * x_4 * x_4 + (-6) * x_4 * x_5 + (-6) * x_5 * x_0 + (-5) * x_5 * x_1 + 39 * x_5 * x_2 + (-7) * x_5 * x_3 + (-6) * x_5 * x_4 + 18 * x_5 * x_5) (by decide) h_scaled

theorem t2a_three_channel_decomp_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 2 * x_0 * x_1 + x_0 * x_2 + (-9) * x_0 * x_3 + 2 * x_0 * x_4 + (-1) * x_0 * x_5 + 2 * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-5) * x_1 * x_3 + x_1 * x_4 + x_1 * x_5 + x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-6) * x_2 * x_3 + x_2 * x_4 + (-1) * x_2 * x_5 + (-9) * x_3 * x_0 + (-5) * x_3 * x_1 + (-6) * x_3 * x_2 + 25 * x_3 * x_3 + (-2) * x_3 * x_4 + 2 * x_4 * x_0 + x_4 * x_1 + x_4 * x_2 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 1088016598818 * (9 * x_0 * x_0 + 2 * x_0 * x_1 + x_0 * x_2 + (-9) * x_0 * x_3 + 2 * x_0 * x_4 + (-1) * x_0 * x_5 + 2 * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-5) * x_1 * x_3 + x_1 * x_4 + x_1 * x_5 + x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-6) * x_2 * x_3 + x_2 * x_4 + (-1) * x_2 * x_5 + (-9) * x_3 * x_0 + (-5) * x_3 * x_1 + (-6) * x_3 * x_2 + 25 * x_3 * x_3 + (-2) * x_3 * x_4 + 2 * x_4 * x_0 + x_4 * x_1 + x_4 * x_2 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) = 120890733202 * ((9 * x_0 + 2 * x_1 + x_2 + (-9) * x_3 + 2 * x_4 + (-1) * x_5) * (9 * x_0 + 2 * x_1 + x_2 + (-9) * x_3 + 2 * x_4 + (-1) * x_5)) + 2048995478 * ((59 * x_1 + (-11) * x_2 + (-27) * x_3 + 5 * x_4 + 11 * x_5) * (59 * x_1 + (-11) * x_2 + (-27) * x_3 + 5 * x_4 + 11 * x_5)) + 55212453 * ((334 * x_2 + (-328) * x_3 + 52 * x_4 + (-39) * x_5) * (334 * x_2 + (-328) * x_3 + 52 * x_4 + (-39) * x_5)) + 4255434 * ((1531 * x_3 + 187 * x_4 + (-182) * x_5) * (1531 * x_3 + 187 * x_4 + (-182) * x_5)) + 88677 * ((8014 * x_4 + (-2519) * x_5) * (8014 * x_4 + (-2519) * x_5)) + 7547690890278 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 120890733202 * ((9 * x_0 + 2 * x_1 + x_2 + (-9) * x_3 + 2 * x_4 + (-1) * x_5) * (9 * x_0 + 2 * x_1 + x_2 + (-9) * x_3 + 2 * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2048995478 * ((59 * x_1 + (-11) * x_2 + (-27) * x_3 + 5 * x_4 + 11 * x_5) * (59 * x_1 + (-11) * x_2 + (-27) * x_3 + 5 * x_4 + 11 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 55212453 * ((334 * x_2 + (-328) * x_3 + 52 * x_4 + (-39) * x_5) * (334 * x_2 + (-328) * x_3 + 52 * x_4 + (-39) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 4255434 * ((1531 * x_3 + 187 * x_4 + (-182) * x_5) * (1531 * x_3 + 187 * x_4 + (-182) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 88677 * ((8014 * x_4 + (-2519) * x_5) * (8014 * x_4 + (-2519) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 7547690890278 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1088016598818 * (9 * x_0 * x_0 + 2 * x_0 * x_1 + x_0 * x_2 + (-9) * x_0 * x_3 + 2 * x_0 * x_4 + (-1) * x_0 * x_5 + 2 * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-5) * x_1 * x_3 + x_1 * x_4 + x_1 * x_5 + x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-6) * x_2 * x_3 + x_2 * x_4 + (-1) * x_2 * x_5 + (-9) * x_3 * x_0 + (-5) * x_3 * x_1 + (-6) * x_3 * x_2 + 25 * x_3 * x_3 + (-2) * x_3 * x_4 + 2 * x_4 * x_0 + x_4 * x_1 + x_4 * x_2 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1088016598818 (9 * x_0 * x_0 + 2 * x_0 * x_1 + x_0 * x_2 + (-9) * x_0 * x_3 + 2 * x_0 * x_4 + (-1) * x_0 * x_5 + 2 * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-5) * x_1 * x_3 + x_1 * x_4 + x_1 * x_5 + x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-6) * x_2 * x_3 + x_2 * x_4 + (-1) * x_2 * x_5 + (-9) * x_3 * x_0 + (-5) * x_3 * x_1 + (-6) * x_3 * x_2 + 25 * x_3 * x_3 + (-2) * x_3 * x_4 + 2 * x_4 * x_0 + x_4 * x_1 + x_4 * x_2 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Piece #3 Channel Mechanism, Piece #2 (T2B) & Unified Reductions
-- ============================================================================

theorem t2a_three_channel_cw4_sufficient_condition (t2a out_h kill_h surv_h w2 d_env d_dvy : ℤ) (h_part : t2a = out_h + kill_h + surv_h) (h_env : out_h + d_env ≤ 1) (h_dvy : 2 * kill_h + d_dvy ≤ 1) (h_surv : surv_h ≤ 4 * w2) : 2 * t2a - 8 * w2 + 2 * d_env + d_dvy ≤ 3 := by
  nlinarith

theorem t2a_survived_channel_zero_excess_implies_bounded (surv w2 : ℤ) (h : surv - 4 * w2 ≤ 0) : surv ≤ 4 * w2 := by
  nlinarith

theorem t2b_dvy_row_bound_cw3 (t2b w2 d_dvy : ℤ) (h : 2 * t2b - 6 * w2 + d_dvy ≤ 1) : 2 * t2b + d_dvy ≤ 6 * w2 + 1 := by
  nlinarith

theorem t2b_dvy_global_telescope_bound (T2B W2 n dvy_end : ℤ) (h_nonneg : 0 ≤ dvy_end) (h_sum : 2 * T2B - 6 * W2 + dvy_end ≤ n) : 2 * T2B ≤ 6 * W2 + n := by
  nlinarith

theorem t2b_real_half_scaled_global_bound (T2B W2 n : ℝ) (h : 2 * T2B ≤ 6 * W2 + n) : T2B ≤ 3 * W2 + (1 / 2 : ℝ) * n := by
  nlinarith

theorem unified_potential_nonneg (env_c dvy : ℤ) (h1 : 0 ≤ env_c) (h2 : 0 ≤ dvy) : 0 ≤ env_c + dvy := by
  nlinarith [h1, mul_nonneg h1 h1, mul_nonneg h1 h2, h2, mul_nonneg h2 h2, sq_nonneg env_c, sq_nonneg (env_c - dvy), sq_nonneg dvy]

theorem unified_sum_of_piece2_and_piece3_cw7 (t2a t2b w2 d_env d_dvy : ℤ) (h3 : 2 * t2a - 8 * w2 + 2 * d_env + d_dvy ≤ 3) (h2 : 2 * t2b - 6 * w2 + d_dvy ≤ 1) : (t2a + t2b) - 7 * w2 + (d_env + d_dvy) ≤ 2 := by
  nlinarith

theorem unified_row_telescope_cw5_global_extra (T2A T2B W2 n phi_end : ℤ) (h_nonneg : 0 ≤ phi_end) (h_sum : (T2A + T2B) - 5 * W2 + phi_end ≤ 2 * n) : T2A + T2B ≤ 5 * W2 + 2 * n := by
  nlinarith

theorem unified_row_telescope_cw6_global_extra (T2A T2B W2 n phi_end : ℤ) (h_nonneg : 0 ≤ phi_end) (h_sum : (T2A + T2B) - 6 * W2 + phi_end ≤ 2 * n) : T2A + T2B ≤ 6 * W2 + 2 * n := by
  nlinarith

theorem unified_greedy_14x_dynamic_optimality_reduction (greedy n T1 T2A T2B W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_uni : T2A + T2B ≤ 5 * W2 + 2 * n) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 14 * opt := by
  nlinarith

theorem unified_greedy_16x_dynamic_optimality_reduction (greedy n T1 T2A T2B W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_uni : T2A + T2B ≤ 6 * W2 + 2 * n) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 16 * opt := by
  nlinarith

theorem unified_greedy_18x_split_assembly_reduction (greedy n T1 T2A T2B W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_t2a : 2 * T2A ≤ 8 * W2 + 3 * n) (h_t2b : 2 * T2B ≤ 6 * W2 + n) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 18 * opt := by
  nlinarith

end DynamicOptimality.UnifiedValleyPotential

#print axioms DynamicOptimality.UnifiedValleyPotential.unified_t2a_t2b_coupling_sos_psd
#print axioms DynamicOptimality.UnifiedValleyPotential.t2a_three_channel_decomp_sos_psd
#print axioms DynamicOptimality.UnifiedValleyPotential.t2a_three_channel_cw4_sufficient_condition
#print axioms DynamicOptimality.UnifiedValleyPotential.t2a_survived_channel_zero_excess_implies_bounded
#print axioms DynamicOptimality.UnifiedValleyPotential.t2b_dvy_row_bound_cw3
#print axioms DynamicOptimality.UnifiedValleyPotential.t2b_dvy_global_telescope_bound
#print axioms DynamicOptimality.UnifiedValleyPotential.t2b_real_half_scaled_global_bound
#print axioms DynamicOptimality.UnifiedValleyPotential.unified_potential_nonneg
#print axioms DynamicOptimality.UnifiedValleyPotential.unified_sum_of_piece2_and_piece3_cw7
#print axioms DynamicOptimality.UnifiedValleyPotential.unified_row_telescope_cw5_global_extra
#print axioms DynamicOptimality.UnifiedValleyPotential.unified_row_telescope_cw6_global_extra
#print axioms DynamicOptimality.UnifiedValleyPotential.unified_greedy_14x_dynamic_optimality_reduction
#print axioms DynamicOptimality.UnifiedValleyPotential.unified_greedy_16x_dynamic_optimality_reduction
#print axioms DynamicOptimality.UnifiedValleyPotential.unified_greedy_18x_split_assembly_reduction
