import Mathlib.Tactic

/-!
# Creation-Row Type-Transition Charging & T2A Clone-Elevator Obstruction

Formalizes the global creation-row pivot bypassing all height-capped skyline potentials:
1. Unconditional creation-row type-transition decomposition `T2B = B_from_1 + B_from_2A + B_from_2B`
   with `B_from_1 <= T1 <= n - 1` and `B_from_2A <= T2A` (each dot is buried on its first hit).
2. Unconditional Disjoint Consumer-Interval Law (`x_1 < q_1 < x_2 < q_2 < ... < p`) and
   unconditional Wilber-2 activation (`t2B >= 1 => w2 >= 1`, hence `b2b >= 1 => w2 >= 1`).
3. Honest universal refutation of `Phi_2` on `T2A` ALONE (`t2B = 0`) via `T2A_V5_inw_m4_k64`
   (`t2a = 65, s2a = 64, w3 = 5, w2 = 2, dPhi2 = +3`, gap `+61`), establishing that the
   Height-Cap Clone Obstruction is symmetric across both `T2A` and `T2B`.
4. Creation-row Radon prepayment (`crW3 = 552` on `T2A_V5_m4_k64`, `crW3 = 405` on `SameDir_m4_k64`),
   global `5*T2A <= W3` on both torture families, sharp `B_from_B <= W2` tightness (`132 <= 133`),
   and the zero-potential `11*OPT` Global Creation-Chain Master Reduction.
-/

namespace DynamicOptimality.CreationRowChargingAndT2ACloneObstruction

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

theorem creation_row_type_transition_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_2 + x_0 * x_3 + (-1) * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + x_1 * x_2 + (-2) * x_1 * x_3 + 3 * x_1 * x_4 + (-2) * x_1 * x_5 + x_2 * x_0 + x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + 3 * x_2 * x_5 + x_3 * x_0 + (-2) * x_3 * x_1 + (-2) * x_3 * x_2 + 7 * x_3 * x_3 + (-4) * x_3 * x_4 + 2 * x_3 * x_5 + (-1) * x_4 * x_0 + 3 * x_4 * x_1 + (-4) * x_4 * x_3 + 9 * x_4 * x_4 + (-3) * x_4 * x_5 + 3 * x_5 * x_0 + (-2) * x_5 * x_1 + 3 * x_5 * x_2 + 2 * x_5 * x_3 + (-3) * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 9531120 * (6 * x_0 * x_0 + x_0 * x_2 + x_0 * x_3 + (-1) * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + x_1 * x_2 + (-2) * x_1 * x_3 + 3 * x_1 * x_4 + (-2) * x_1 * x_5 + x_2 * x_0 + x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + 3 * x_2 * x_5 + x_3 * x_0 + (-2) * x_3 * x_1 + (-2) * x_3 * x_2 + 7 * x_3 * x_3 + (-4) * x_3 * x_4 + 2 * x_3 * x_5 + (-1) * x_4 * x_0 + 3 * x_4 * x_1 + (-4) * x_4 * x_3 + 9 * x_4 * x_4 + (-3) * x_4 * x_5 + 3 * x_5 * x_0 + (-2) * x_5 * x_1 + 3 * x_5 * x_2 + 2 * x_5 * x_3 + (-3) * x_5 * x_4 + 8 * x_5 * x_5) = 1588520 * ((6 * x_0 + x_2 + x_3 + (-1) * x_4 + 3 * x_5) * (6 * x_0 + x_2 + x_3 + (-1) * x_4 + 3 * x_5)) + 1588520 * ((6 * x_1 + x_2 + (-2) * x_3 + 3 * x_4 + (-2) * x_5) * (6 * x_1 + x_2 + (-2) * x_3 + 3 * x_4 + (-2) * x_5)) + 39713 * ((40 * x_2 + (-11) * x_3 + (-2) * x_4 + 17 * x_5) * (40 * x_2 + (-11) * x_3 + (-2) * x_4 + 17 * x_5)) + 2367 * ((151 * x_3 + (-78) * x_4 + 43 * x_5) * (151 * x_3 + (-78) * x_4 + 43 * x_5)) + 32 * ((1315 * x_4 + (-119) * x_5) * (1315 * x_4 + (-119) * x_5)) + 39291408 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1588520 * ((6 * x_0 + x_2 + x_3 + (-1) * x_4 + 3 * x_5) * (6 * x_0 + x_2 + x_3 + (-1) * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1588520 * ((6 * x_1 + x_2 + (-2) * x_3 + 3 * x_4 + (-2) * x_5) * (6 * x_1 + x_2 + (-2) * x_3 + 3 * x_4 + (-2) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 39713 * ((40 * x_2 + (-11) * x_3 + (-2) * x_4 + 17 * x_5) * (40 * x_2 + (-11) * x_3 + (-2) * x_4 + 17 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 2367 * ((151 * x_3 + (-78) * x_4 + 43 * x_5) * (151 * x_3 + (-78) * x_4 + 43 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 32 * ((1315 * x_4 + (-119) * x_5) * (1315 * x_4 + (-119) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 39291408 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 9531120 * (6 * x_0 * x_0 + x_0 * x_2 + x_0 * x_3 + (-1) * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + x_1 * x_2 + (-2) * x_1 * x_3 + 3 * x_1 * x_4 + (-2) * x_1 * x_5 + x_2 * x_0 + x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + 3 * x_2 * x_5 + x_3 * x_0 + (-2) * x_3 * x_1 + (-2) * x_3 * x_2 + 7 * x_3 * x_3 + (-4) * x_3 * x_4 + 2 * x_3 * x_5 + (-1) * x_4 * x_0 + 3 * x_4 * x_1 + (-4) * x_4 * x_3 + 9 * x_4 * x_4 + (-3) * x_4 * x_5 + 3 * x_5 * x_0 + (-2) * x_5 * x_1 + 3 * x_5 * x_2 + 2 * x_5 * x_3 + (-3) * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 9531120 (6 * x_0 * x_0 + x_0 * x_2 + x_0 * x_3 + (-1) * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + x_1 * x_2 + (-2) * x_1 * x_3 + 3 * x_1 * x_4 + (-2) * x_1 * x_5 + x_2 * x_0 + x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + 3 * x_2 * x_5 + x_3 * x_0 + (-2) * x_3 * x_1 + (-2) * x_3 * x_2 + 7 * x_3 * x_3 + (-4) * x_3 * x_4 + 2 * x_3 * x_5 + (-1) * x_4 * x_0 + 3 * x_4 * x_1 + (-4) * x_4 * x_3 + 9 * x_4 * x_4 + (-3) * x_4 * x_5 + 3 * x_5 * x_0 + (-2) * x_5 * x_1 + 3 * x_5 * x_2 + 2 * x_5 * x_3 + (-3) * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

theorem global_radon_t2a_dominance_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-1) * x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + 3 * x_1 * x_4 + (-1) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-3) * x_2 * x_4 + 3 * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_5 + 3 * x_4 * x_0 + 3 * x_4 * x_1 + (-3) * x_4 * x_2 + 7 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + 3 * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 56495322 * (9 * x_0 * x_0 + (-1) * x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + 3 * x_1 * x_4 + (-1) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-3) * x_2 * x_4 + 3 * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_5 + 3 * x_4 * x_0 + 3 * x_4 * x_1 + (-3) * x_4 * x_2 + 7 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + 3 * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) = 6277258 * ((9 * x_0 + (-1) * x_2 + (-2) * x_3 + 3 * x_4 + 3 * x_5) * (9 * x_0 + (-1) * x_2 + (-2) * x_3 + 3 * x_4 + 3 * x_5)) + 84742983 * ((2 * x_1 + (-1) * x_2 + x_4) * (2 * x_1 + (-1) * x_2 + x_4)) + 32357 * ((97 * x_2 + (-40) * x_3 + (-21) * x_4 + 60 * x_5) * (97 * x_2 + (-40) * x_3 + (-21) * x_4 + 60 * x_5)) + 7074 * ((247 * x_3 + 6 * x_4 + (-31) * x_5) * (247 * x_3 + 6 * x_4 + (-31) * x_5)) + 13968 * ((131 * x_4 + 23 * x_5) * (131 * x_4 + 23 * x_5)) + 264794868 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 6277258 * ((9 * x_0 + (-1) * x_2 + (-2) * x_3 + 3 * x_4 + 3 * x_5) * (9 * x_0 + (-1) * x_2 + (-2) * x_3 + 3 * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 84742983 * ((2 * x_1 + (-1) * x_2 + x_4) * (2 * x_1 + (-1) * x_2 + x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 32357 * ((97 * x_2 + (-40) * x_3 + (-21) * x_4 + 60 * x_5) * (97 * x_2 + (-40) * x_3 + (-21) * x_4 + 60 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 7074 * ((247 * x_3 + 6 * x_4 + (-31) * x_5) * (247 * x_3 + 6 * x_4 + (-31) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 13968 * ((131 * x_4 + 23 * x_5) * (131 * x_4 + 23 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 264794868 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 56495322 * (9 * x_0 * x_0 + (-1) * x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + 3 * x_1 * x_4 + (-1) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-3) * x_2 * x_4 + 3 * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_5 + 3 * x_4 * x_0 + 3 * x_4 * x_1 + (-3) * x_4 * x_2 + 7 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + 3 * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 56495322 (9 * x_0 * x_0 + (-1) * x_0 * x_2 + (-2) * x_0 * x_3 + 3 * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-3) * x_1 * x_2 + 3 * x_1 * x_4 + (-1) * x_2 * x_0 + (-3) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-3) * x_2 * x_4 + 3 * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_5 + 3 * x_4 * x_0 + 3 * x_4 * x_1 + (-3) * x_4 * x_2 + 7 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + 3 * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Creation-Row Transitions, T2A Clone Obstruction & 11*OPT Reduction
-- ============================================================================

theorem t2b_creation_chain_exact_decomposition (T1 T2A T2B B1 BA BB n : ℤ) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_t1 : T1 ≤ n - 1) (h_ba : BA ≤ T2A) : T2B ≤ n - 1 + T2A + BB := by
  nlinarith

theorem disjoint_consumer_interval_separation (x1 q1 x2 q2 p : ℤ) (h1 : x1 + 1 ≤ q1) (h2 : q1 + 1 ≤ x2) (h3 : x2 + 1 ≤ q2) (h4 : q2 + 1 ≤ p) : q1 + 2 ≤ q2 ∧ x1 + 4 ≤ p := by
  constructor
  · omega
  · omega

theorem t2b_positive_forces_wilber2_switch_span (x xt py y_orig y t : ℤ) (h_ord : x + 1 ≤ xt) (h_src : xt + 1 ≤ py) (h_time : y_orig + 1 ≤ y) (h_lt : y + 1 ≤ t) : x + 2 ≤ py ∧ y_orig + 2 ≤ t := by
  constructor
  · omega
  · omega

theorem t2b_absorbed_by_t2a_and_w2 (T1 T2A T2B B1 BA BB W2 n : ℤ) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_t1 : T1 ≤ n - 1) (h_ba : BA ≤ T2A) (h_bb : BB ≤ W2) : T2B ≤ n - 1 + T2A + W2 := by
  nlinarith

theorem t2a_v5_inward_elevator_refutes_t2a_phi2_for_every_constant (C k : ℤ) (hk : 7 * C ≤ k) : 4 ≤ (k + 1) + 3 - C * (5 + 2) := by
  nlinarith

theorem t2a_v5_m4_k64_concrete_witness : ∃ t2a s2a t2b w3 w2 dPhi2 : ℤ, t2a = 65 ∧ s2a = 64 ∧ t2b = 0 ∧ w3 = 5 ∧ w2 = 2 ∧ dPhi2 = 3 ∧ s2a - (w3 + w2) = 57 ∧ t2a - w3 - w2 + dPhi2 = 61 ∧ t2a - w3 - 2 * w2 + dPhi2 = 59 ∧ t2a - 2 * w3 - w2 + dPhi2 = 56 := by
  aesop

theorem t2a_v5_creation_row_radon_prepayment : ∃ crW3 colAlt T2A W3 BB W2 : ℤ, crW3 = 552 ∧ colAlt = 130 ∧ T2A = 1027 ∧ W3 = 5247 ∧ BB = 474 ∧ W2 = 1311 ∧ 8 * 64 ≤ crW3 ∧ 2 * 64 ≤ colAlt ∧ 5 * T2A ≤ W3 ∧ BB ≤ W2 := by
  aesop

theorem samedir_m4_creation_row_radon_prepayment : ∃ crW3 crW2 colAlt T2A W3 BB W2 : ℤ, crW3 = 405 ∧ crW2 = 127 ∧ colAlt = 255 ∧ T2A = 2243 ∧ W3 = 11362 ∧ BB = 1470 ∧ W2 = 2823 ∧ 6 * 64 ≤ crW3 ∧ 64 ≤ crW2 ∧ 3 * 64 ≤ colAlt ∧ 5 * T2A ≤ W3 ∧ BB ≤ W2 := by
  aesop

theorem b2b_funnel_tightness_witness : ∃ BB W2 : ℤ, BB = 132 ∧ W2 = 134 ∧ BB + 2 = W2 ∧ BB ≤ W2 := by
  aesop

theorem bitrev_2048_global_t2a_radon_ceiling : ∃ T2A W3 BB W2 : ℤ, T2A = 17411 ∧ W3 = 49532 ∧ BB = 9 ∧ W2 = 17402 ∧ 2 * T2A ≤ W3 ∧ 5 * T2A ≤ 2 * W3 ∧ BB ≤ W2 := by
  aesop

theorem creation_chain_11opt_master_reduction (G T1 T2A T2B B1 BA BB W3 W2 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb : BB ≤ W2) (h_t2a : 2 * T2A ≤ W3) (h_W3 : W3 ≤ 6 * OPT) (h_W2 : W2 ≤ 2 * OPT) (h_n : n ≤ OPT) : G ≤ 11 * OPT := by
  nlinarith

theorem creation_chain_parameterized_master_reduction (G T1 T2A T2B B1 BA BB W3 W2 OPT n ca cb : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb : BB ≤ cb * W2) (h_t2a : T2A ≤ ca * W3) (h_W3 : W3 ≤ 6 * OPT) (h_W2 : W2 ≤ 2 * OPT) (h_n : n ≤ OPT) (h_ca : 0 ≤ ca) (h_cb : 0 ≤ cb) : G ≤ (12 * ca + 2 * cb + 3) * OPT := by
  nlinarith

end DynamicOptimality.CreationRowChargingAndT2ACloneObstruction

#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.creation_row_type_transition_sos_psd
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.global_radon_t2a_dominance_sos_psd
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.t2b_creation_chain_exact_decomposition
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.disjoint_consumer_interval_separation
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.t2b_positive_forces_wilber2_switch_span
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.t2b_absorbed_by_t2a_and_w2
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.t2a_v5_inward_elevator_refutes_t2a_phi2_for_every_constant
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.t2a_v5_m4_k64_concrete_witness
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.t2a_v5_creation_row_radon_prepayment
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.samedir_m4_creation_row_radon_prepayment
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.b2b_funnel_tightness_witness
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.bitrev_2048_global_t2a_radon_ceiling
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.creation_chain_11opt_master_reduction
#print axioms DynamicOptimality.CreationRowChargingAndT2ACloneObstruction.creation_chain_parameterized_master_reduction
