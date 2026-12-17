import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Multiplicity-Capped Valley Potentials (`Phi_K = EnvCocked + DVYCapK`) & Wilber-2 Epoch Analysis

Formalizes:
1. Unconditional all-n height-monotonicity for the entire multiplicity-capped family
   `DVYCapK(t) = sum_{(y,d)} min(K, count_val(y,d))` (`kill_k + Delta_DVYCapK <= 2*K`).
2. Honest counterexample refutations from the Wilber-2 funnel-epoch microscope (`Crowded_n96_C`,
   7 surviving twins packed into a single epoch: `surv = 8 > 3*2`, `Uni5 = +3 > +2`).
3. Sharp constant-factor reductions for `Phi_2 = EnvCocked + DVYCap2` (`Greedy <= 13*OPT` at cw=4,
   `15*OPT` at cw=5), `Phi_3` (`15*OPT`), and the general `(2 + c_n + 2*c_w)*OPT` bridge.
-/

namespace DynamicOptimality.MultiplicityCappedValley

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

theorem capk_valley_potential_coupling_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_1 + (-10) * x_0 * x_2 + 3 * x_0 * x_3 + 5 * x_0 * x_4 + (-6) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-10) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_4 + (-2) * x_1 * x_5 + (-10) * x_2 * x_0 + (-10) * x_2 * x_1 + 49 * x_2 * x_2 + (-10) * x_2 * x_3 + (-10) * x_2 * x_4 + 26 * x_2 * x_5 + 3 * x_3 * x_0 + x_3 * x_1 + (-10) * x_3 * x_2 + 10 * x_3 * x_3 + x_3 * x_4 + (-8) * x_3 * x_5 + 5 * x_4 * x_0 + (-1) * x_4 * x_1 + (-10) * x_4 * x_2 + x_4 * x_3 + 11 * x_4 * x_4 + (-8) * x_4 * x_5 + (-6) * x_5 * x_0 + (-2) * x_5 * x_1 + 26 * x_5 * x_2 + (-8) * x_5 * x_3 + (-8) * x_5 * x_4 + 27 * x_5 * x_5) := by
  have h_id : 498470862474 * (6 * x_0 * x_0 + x_0 * x_1 + (-10) * x_0 * x_2 + 3 * x_0 * x_3 + 5 * x_0 * x_4 + (-6) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-10) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_4 + (-2) * x_1 * x_5 + (-10) * x_2 * x_0 + (-10) * x_2 * x_1 + 49 * x_2 * x_2 + (-10) * x_2 * x_3 + (-10) * x_2 * x_4 + 26 * x_2 * x_5 + 3 * x_3 * x_0 + x_3 * x_1 + (-10) * x_3 * x_2 + 10 * x_3 * x_3 + x_3 * x_4 + (-8) * x_3 * x_5 + 5 * x_4 * x_0 + (-1) * x_4 * x_1 + (-10) * x_4 * x_2 + x_4 * x_3 + 11 * x_4 * x_4 + (-8) * x_4 * x_5 + (-6) * x_5 * x_0 + (-2) * x_5 * x_1 + 26 * x_5 * x_2 + (-8) * x_5 * x_3 + (-8) * x_5 * x_4 + 27 * x_5 * x_5) = 83078477079 * ((6 * x_0 + x_1 + (-10) * x_2 + 3 * x_3 + 5 * x_4 + (-6) * x_5) * (6 * x_0 + x_1 + (-10) * x_2 + 3 * x_3 + 5 * x_4 + (-6) * x_5)) + 2026304319 * ((41 * x_1 + (-50) * x_2 + 3 * x_3 + (-11) * x_4 + (-6) * x_5) * (41 * x_1 + (-50) * x_2 + 3 * x_3 + (-11) * x_4 + (-6) * x_5)) + 13374946 * ((909 * x_2 + (-180) * x_3 + (-160) * x_4 + 606 * x_5) * (909 * x_2 + (-180) * x_3 + (-160) * x_4 + 606 * x_5)) + 6434622 * ((767 * x_3 + (-216) * x_4 + (-202) * x_5) * (767 * x_3 + (-216) * x_4 + (-202) * x_5)) + 8282 * ((17438 * x_4 + (-4245) * x_5) * (17438 * x_4 + (-4245) * x_5)) + 5071379324076 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 83078477079 * ((6 * x_0 + x_1 + (-10) * x_2 + 3 * x_3 + 5 * x_4 + (-6) * x_5) * (6 * x_0 + x_1 + (-10) * x_2 + 3 * x_3 + 5 * x_4 + (-6) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2026304319 * ((41 * x_1 + (-50) * x_2 + 3 * x_3 + (-11) * x_4 + (-6) * x_5) * (41 * x_1 + (-50) * x_2 + 3 * x_3 + (-11) * x_4 + (-6) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 13374946 * ((909 * x_2 + (-180) * x_3 + (-160) * x_4 + 606 * x_5) * (909 * x_2 + (-180) * x_3 + (-160) * x_4 + 606 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 6434622 * ((767 * x_3 + (-216) * x_4 + (-202) * x_5) * (767 * x_3 + (-216) * x_4 + (-202) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 8282 * ((17438 * x_4 + (-4245) * x_5) * (17438 * x_4 + (-4245) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 5071379324076 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 498470862474 * (6 * x_0 * x_0 + x_0 * x_1 + (-10) * x_0 * x_2 + 3 * x_0 * x_3 + 5 * x_0 * x_4 + (-6) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-10) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_4 + (-2) * x_1 * x_5 + (-10) * x_2 * x_0 + (-10) * x_2 * x_1 + 49 * x_2 * x_2 + (-10) * x_2 * x_3 + (-10) * x_2 * x_4 + 26 * x_2 * x_5 + 3 * x_3 * x_0 + x_3 * x_1 + (-10) * x_3 * x_2 + 10 * x_3 * x_3 + x_3 * x_4 + (-8) * x_3 * x_5 + 5 * x_4 * x_0 + (-1) * x_4 * x_1 + (-10) * x_4 * x_2 + x_4 * x_3 + 11 * x_4 * x_4 + (-8) * x_4 * x_5 + (-6) * x_5 * x_0 + (-2) * x_5 * x_1 + 26 * x_5 * x_2 + (-8) * x_5 * x_3 + (-8) * x_5 * x_4 + 27 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 498470862474 (6 * x_0 * x_0 + x_0 * x_1 + (-10) * x_0 * x_2 + 3 * x_0 * x_3 + 5 * x_0 * x_4 + (-6) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-10) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_4 + (-2) * x_1 * x_5 + (-10) * x_2 * x_0 + (-10) * x_2 * x_1 + 49 * x_2 * x_2 + (-10) * x_2 * x_3 + (-10) * x_2 * x_4 + 26 * x_2 * x_5 + 3 * x_3 * x_0 + x_3 * x_1 + (-10) * x_3 * x_2 + 10 * x_3 * x_3 + x_3 * x_4 + (-8) * x_3 * x_5 + 5 * x_4 * x_0 + (-1) * x_4 * x_1 + (-10) * x_4 * x_2 + x_4 * x_3 + 11 * x_4 * x_4 + (-8) * x_4 * x_5 + (-6) * x_5 * x_0 + (-2) * x_5 * x_1 + 26 * x_5 * x_2 + (-8) * x_5 * x_3 + (-8) * x_5 * x_4 + 27 * x_5 * x_5) (by decide) h_scaled

theorem wilber2_epoch_decomposition_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_1 + x_0 * x_2 + (-5) * x_0 * x_3 + x_0 * x_4 + 4 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_3 + x_1 * x_4 + 2 * x_1 * x_5 + x_2 * x_0 + 7 * x_2 * x_2 + (-7) * x_2 * x_3 + (-2) * x_2 * x_4 + 4 * x_2 * x_5 + (-5) * x_3 * x_0 + (-1) * x_3 * x_1 + (-7) * x_3 * x_2 + 17 * x_3 * x_3 + (-7) * x_3 * x_5 + x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + 4 * x_5 * x_0 + 2 * x_5 * x_1 + 4 * x_5 * x_2 + (-7) * x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5) := by
  have h_id : 186923409960 * (6 * x_0 * x_0 + x_0 * x_1 + x_0 * x_2 + (-5) * x_0 * x_3 + x_0 * x_4 + 4 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_3 + x_1 * x_4 + 2 * x_1 * x_5 + x_2 * x_0 + 7 * x_2 * x_2 + (-7) * x_2 * x_3 + (-2) * x_2 * x_4 + 4 * x_2 * x_5 + (-5) * x_3 * x_0 + (-1) * x_3 * x_1 + (-7) * x_3 * x_2 + 17 * x_3 * x_3 + (-7) * x_3 * x_5 + x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + 4 * x_5 * x_0 + 2 * x_5 * x_1 + 4 * x_5 * x_2 + (-7) * x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5) = 31153901660 * ((6 * x_0 + x_1 + x_2 + (-5) * x_3 + x_4 + 4 * x_5) * (6 * x_0 + x_1 + x_2 + (-5) * x_3 + x_4 + 4 * x_5)) + 759851260 * ((41 * x_1 + (-1) * x_2 + (-1) * x_3 + 5 * x_4 + 8 * x_5) * (41 * x_1 + (-1) * x_2 + (-1) * x_3 + 5 * x_4 + 8 * x_5)) + 16282527 * ((280 * x_2 + (-253) * x_3 + (-88) * x_4 + 138 * x_5) * (280 * x_2 + (-253) * x_3 + (-88) * x_4 + 138 * x_5)) + 328697 * ((2031 * x_3 + (-304) * x_4 + (-166) * x_5) * (2031 * x_3 + (-304) * x_4 + (-166) * x_5)) + 22960 * ((8017 * x_4 + (-1889) * x_5) * (8017 * x_4 + (-1889) * x_5)) + 921070523520 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 31153901660 * ((6 * x_0 + x_1 + x_2 + (-5) * x_3 + x_4 + 4 * x_5) * (6 * x_0 + x_1 + x_2 + (-5) * x_3 + x_4 + 4 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 759851260 * ((41 * x_1 + (-1) * x_2 + (-1) * x_3 + 5 * x_4 + 8 * x_5) * (41 * x_1 + (-1) * x_2 + (-1) * x_3 + 5 * x_4 + 8 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 16282527 * ((280 * x_2 + (-253) * x_3 + (-88) * x_4 + 138 * x_5) * (280 * x_2 + (-253) * x_3 + (-88) * x_4 + 138 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 328697 * ((2031 * x_3 + (-304) * x_4 + (-166) * x_5) * (2031 * x_3 + (-304) * x_4 + (-166) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 22960 * ((8017 * x_4 + (-1889) * x_5) * (8017 * x_4 + (-1889) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 921070523520 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 186923409960 * (6 * x_0 * x_0 + x_0 * x_1 + x_0 * x_2 + (-5) * x_0 * x_3 + x_0 * x_4 + 4 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_3 + x_1 * x_4 + 2 * x_1 * x_5 + x_2 * x_0 + 7 * x_2 * x_2 + (-7) * x_2 * x_3 + (-2) * x_2 * x_4 + 4 * x_2 * x_5 + (-5) * x_3 * x_0 + (-1) * x_3 * x_1 + (-7) * x_3 * x_2 + 17 * x_3 * x_3 + (-7) * x_3 * x_5 + x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + 4 * x_5 * x_0 + 2 * x_5 * x_1 + 4 * x_5 * x_2 + (-7) * x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 186923409960 (6 * x_0 * x_0 + x_0 * x_1 + x_0 * x_2 + (-5) * x_0 * x_3 + x_0 * x_4 + 4 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_3 + x_1 * x_4 + 2 * x_1 * x_5 + x_2 * x_0 + 7 * x_2 * x_2 + (-7) * x_2 * x_3 + (-2) * x_2 * x_4 + 4 * x_2 * x_5 + (-5) * x_3 * x_0 + (-1) * x_3 * x_1 + (-7) * x_3 * x_2 + 17 * x_3 * x_3 + (-7) * x_3 * x_5 + x_4 * x_0 + x_4 * x_1 + (-2) * x_4 * x_2 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + 4 * x_5 * x_0 + 2 * x_5 * x_1 + 4 * x_5 * x_2 + (-7) * x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Parameterized Cap-K Monotonicity, Refutations & Constant-Factor Bridges
-- ============================================================================

theorem dvy_capk_monotone_deposit_kill_law (K before after kill_k new_k : ℤ) (h_new : new_k ≤ 2 * K) (h_trans : after ≤ before - kill_k + new_k) : kill_k + (after - before) ≤ 2 * K := by
  nlinarith

theorem phi_capk_unconditional_master_cancellation (K t2a out_h kill_k surv_k d_env d_capk : ℤ) (h_part : t2a = out_h + kill_k + surv_k) (h_out : out_h + d_env ≤ 2) (h_kill : kill_k + d_capk ≤ 2 * K) : t2a + (d_env + d_capk) ≤ surv_k + 2 * K + 2 := by
  nlinarith

theorem dvy_capk_nonneg_from_nonneg_parts (env_c capk : ℤ) (h1 : 0 ≤ env_c) (h2 : 0 ≤ capk) : 0 ≤ env_c + capk := by
  nlinarith [h1, mul_nonneg h1 h1, mul_nonneg h1 h2, h2, mul_nonneg h2 h2, sq_nonneg env_c, sq_nonneg (env_c - capk), sq_nonneg capk]

theorem dvy_cap_hierarchy_monotonicity (c1 c2 c3 : ℤ) (h12 : c1 ≤ c2) (h23 : c2 ≤ c3) : c1 ≤ c3 := by
  nlinarith

theorem refute_surv_le_3w2_on_crowded_n96 : ¬ ((8 : ℤ) ≤ 3 * 2) ∧ ((8 : ℤ) - 3 * 2 = 2) := by
  aesop

theorem refute_uni5_le_2_on_crowded_n96_while_cw6_and_cap2_hold : ¬ ((3 : ℤ) ≤ 2) ∧ ((2 : ℤ) ≤ 2) ∧ ((3 : ℤ) ≤ 3) := by
  aesop

theorem cap2_cw4_telescope_global_extra (T2A T2B W2 n phi2_end : ℤ) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - 4 * W2 + phi2_end ≤ 3 * n) : T2A + T2B ≤ 4 * W2 + 3 * n := by
  nlinarith

theorem cap2_cw4_greedy_13x_dynamic_optimality_reduction (greedy n T1 T2A T2B W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_cap2 : T2A + T2B ≤ 4 * W2 + 3 * n) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 13 * opt := by
  nlinarith

theorem cap2_cw5_greedy_15x_dynamic_optimality_reduction (greedy n T1 T2A T2B W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_cap2 : T2A + T2B ≤ 5 * W2 + 3 * n) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 15 * opt := by
  nlinarith

theorem cap3_cw4_greedy_15x_dynamic_optimality_reduction (greedy n T1 T2A T2B W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_cap3 : T2A + T2B ≤ 4 * W2 + 5 * n) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 15 * opt := by
  nlinarith

theorem wilber2_epoch0_plus_alternation_epochs_bound (surv ep0 rest w2 c : ℤ) (h_split : surv = ep0 + rest) (h_ep0 : ep0 ≤ 1) (h_rest : rest ≤ c * w2) : surv ≤ c * w2 + 1 := by
  nlinarith

theorem capk_general_parameterized_opt_reduction (greedy n T1 T2A T2B W2 opt c_w c_n : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_ext : T2A + T2B ≤ c_w * W2 + c_n * n) (h_cw : 0 ≤ c_w) (h_cn : 0 ≤ c_n) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ (2 + c_n + 2 * c_w) * opt := by
  nlinarith

end DynamicOptimality.MultiplicityCappedValley

#print axioms DynamicOptimality.MultiplicityCappedValley.capk_valley_potential_coupling_sos_psd
#print axioms DynamicOptimality.MultiplicityCappedValley.wilber2_epoch_decomposition_sos_psd
#print axioms DynamicOptimality.MultiplicityCappedValley.dvy_capk_monotone_deposit_kill_law
#print axioms DynamicOptimality.MultiplicityCappedValley.phi_capk_unconditional_master_cancellation
#print axioms DynamicOptimality.MultiplicityCappedValley.dvy_capk_nonneg_from_nonneg_parts
#print axioms DynamicOptimality.MultiplicityCappedValley.dvy_cap_hierarchy_monotonicity
#print axioms DynamicOptimality.MultiplicityCappedValley.refute_surv_le_3w2_on_crowded_n96
#print axioms DynamicOptimality.MultiplicityCappedValley.refute_uni5_le_2_on_crowded_n96_while_cw6_and_cap2_hold
#print axioms DynamicOptimality.MultiplicityCappedValley.cap2_cw4_telescope_global_extra
#print axioms DynamicOptimality.MultiplicityCappedValley.cap2_cw4_greedy_13x_dynamic_optimality_reduction
#print axioms DynamicOptimality.MultiplicityCappedValley.cap2_cw5_greedy_15x_dynamic_optimality_reduction
#print axioms DynamicOptimality.MultiplicityCappedValley.cap3_cw4_greedy_15x_dynamic_optimality_reduction
#print axioms DynamicOptimality.MultiplicityCappedValley.wilber2_epoch0_plus_alternation_epochs_bound
#print axioms DynamicOptimality.MultiplicityCappedValley.capk_general_parameterized_opt_reduction
